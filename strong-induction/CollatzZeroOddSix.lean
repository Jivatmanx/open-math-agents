import CollatzZeroLiteral
import CollatzZeroBase

namespace CollatzZeroOddSix
open CollatzStrongInduction CollatzZero CollatzZeroLicenses CollatzNormalizedCatalogue CollatzExactDepth
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem upper (x W : ℕ) (form : 9*x=41+512*W) : landing 9 (x-1)=3*W+2 := by
  have tag := CollatzZeroRows.residue_of_product _ _ _ _ _ 57 289 form (by decide) (by decide)
  let a := x/512
  have rep : x=289+512*a := by dsimp [a]; rw [←tag,Nat.mod_add_div]
  have wf : W=5+9*a := by rw [rep] at form; clear tag rep; omega
  have b : x-1=288+2^9*a := by rw [rep]; omega
  have tr : landing 9 288=17 ∧ oddCount 9 288=3 := by decide +kernel
  rw [b,landing_cylinder,tr.1,tr.2,wf]; ring

private theorem high_pair (v : ℕ) (tag : v%4=3) :
    landing 2 (v-1)=landing 2 (3*v-1) := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem meeting (H W s u : ℕ) (big : 3≤H) (tag : H%2≠0) (odd : u%2=1)
    (run : W+1=2^(s+3)*u) (form : A (m H)=41+512*W) :
    landing (s+11) (Z (m H))=landing (s+11) (X (m H)) ∨
    landing (s+11) (Z (m H))=landing (s+11) (X (m H+1)) := by
  let k := m H
  have p : 0<u := by omega
  have sc : 2^(s+3)*u=8*(2^s*u) := by rw [pow_add]; ring
  have wo : W%2=1 := by omega
  have zero := (exact_prefix H 6 W big wo (by rw [pole,if_neg tag]; exact form)).2
  change landing 6 (Z k)=W at zero
  have rep : 9*9^k=41+512*W := by change 9^(k+1)=_ at form; rw [pow_succ,Nat.mul_comm] at form; exact form
  have hi := upper (9^k) W rep
  have clockHi := (clocks 3 6 (9^k-1)).1
  rw [CollatzZeroLiteral.normalize,show 3+6=9 by decide,hi] at clockHi
  have e : (9^(k+1)-1)+472=2^12*(2^s*u) := by change 9^(k+1)=_ at form; omega
  have low := negative 12 (9^(k+1)-1) 472 (2^s*u) 2 1 e (by decide +kernel)
  have l : landing 12 (9^(k+1)-1)=2^s*(9*u)-1 := by
    rw [show 2^s*(9*u)=9*(2^s*u) by ring]; omega
  have clockLo := (clocks 3 9 (9^(k+1)-1)).1
  rw [CollatzZeroLiteral.normalize,show 3+9=12 by decide,l] at clockLo
  have mid := (CollatzMersenneShadow.climb (s+3) u p).1
  have high := (CollatzMersenneShadow.climb (s+3) (3*u) (by omega)).1
  have tail := (CollatzMersenneShadow.climb s (9*u) (by omega)).1
  let v := 3^s*(9*u)
  have coeff : 3^(s+3)*u=3*v := by dsimp [v]; rw [pow_add]; ring
  have vg : v%2=1 := by
    have eq := ((by decide : (3:ℕ) ≡ 1 [MOD 2]).pow s)
    change 3^s%2=1^s%2 at eq
    rw [one_pow] at eq; dsimp [v]; simp [Nat.mul_mod,eq,odd]
  have z : landing (s+9) (Z k)=3*v-1 := by
    rw [show s+9=6+(s+3) by omega,(clocks _ _ _).1,zero,show W=2^(s+3)*u-1 by omega,mid,coeff]
  have a : landing (s+9) (X k)=3*(3*v)-1 := by
    rw [show s+9=6+(s+3) by omega,(clocks _ _ _).1,←clockHi,
      show 3*W+2=2^(s+3)*(3*u)-1 by rw [show 2^(s+3)*(3*u)=3*(2^(s+3)*u) by ring]; omega,
      high,show 3^(s+3)*(3*u)=3*(3*v) by rw [←coeff]; ring]
  have b : landing (s+9) (X (k+1))=v-1 := by
    rw [show s+9=9+s by omega,(clocks _ _ _).1,←clockLo,tail]
  change landing (s+11) (Z k)=landing (s+11) (X k) ∨ _
  rw [show s+11=(s+9)+2 by omega,(clocks _ _ (Z k)).1,(clocks _ _ (X k)).1,
      (clocks _ _ (X (m H+1))).1,z,a,b]
  rcases (show (3*v)%4=3 ∨ v%4=3 by omega) with ph|ph
  · exact Or.inl (high_pair _ ph)
  · exact Or.inr (high_pair _ ph).symm

end CollatzZeroOddSix
