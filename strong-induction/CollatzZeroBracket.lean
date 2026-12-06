import CollatzZeroBase

namespace CollatzZeroNeighbours
open CollatzStrongInduction CollatzCrest CollatzZero CollatzZeroLicenses CollatzRiseRoutes
set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- The initial odd run selects one of the two supplied ordinary components. -/
theorem bracket (y : ℕ) (odd : y%2=1) (lo : Good (y-1)) (hi : Good (3*y+2)) :
    Good y := by
  obtain ⟨r,u,ou,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show y+1≠0 by omega)
  cases r with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp ou; omega
  | succ s =>
    have up := Nat.odd_iff.mp ou
    have pos : 0<u := by omega
    have v : y=U (s+1) u := by dsimp [U]; omega
    have pp : 0<2^s*u := by positivity
    have coeff : 2^(s+1)*u=2*(2^s*u) := by rw [pow_succ]; ring
    have small : Good (U s u) := by
      rw [show y-1=2*(U s u) by dsimp [U]; omega] at lo
      exact (even_step _).mp lo
    have big : Good (U (s+1+1) u) := by
      rw [show U (s+1+1) u=2*y+1 by
        dsimp only [U]; rw [show 2^(s+1+1)*u=2*(2^(s+1)*u) by rw [pow_succ]; ring]; omega]
      exact (odd_pair y).mpr hi
    rw [v]
    have par : (3^s*u)%2=1 := by
      have z := (by decide : (3:ℕ) ≡ 1 [MOD 2]).pow s
      change 3^s%2=1^s%2 at z
      rw [one_pow] at z
      simp [Nat.mul_mod,z,up]
    by_cases phase : 3^s*u%4=3
    · exact (pair_good s u pos phase).mp small
    · apply (pair_good (s+1) u pos _).mpr big
      rw [show 3^(s+1)*u=3*(3^s*u) by rw [pow_succ]; ring]; omega

theorem bracket_third (y v : ℕ) (odd : y%2=1) (eq : y=3*v+2)
    (lo : Good v) (hi : Good (3*y+2)) : Good y := by
  apply bracket y odd _ hi
  have od : v%2=1 := by omega
  have ev : y-1=3*v+1 := by omega
  rw [ev]; exact (odd_step v od).mp lo

end CollatzZeroNeighbours
