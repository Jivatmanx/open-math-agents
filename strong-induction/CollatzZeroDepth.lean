import CollatzZeroCore

namespace CollatzZeroDepth
open CollatzStrongInduction CollatzZero
set_option autoImplicit false

/-- The odd factor makes D+3 exactly the binary valuation of the difference. -/
theorem depth_exists (H : ℕ) (big : 3≤H) :
    ∃ D W, 4≤D ∧ W%2=1 ∧ A (m H)=pole H+2^(D+3)*W ∧ landing D (Z (m H))=W := by
  have f := family H big
  have mod : A (m H)%128=pole H := by
    rw [A,pow_succ,Nat.mul_mod,f.2.2,pole]
    split <;> decide
  let u := A (m H)/128
  have eq : A (m H)=pole H+128*u := by dsimp [u]; rw [←mod,Nat.mod_add_div]
  have high := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) (show 3≤m H+1 by omega)
  change 729≤A (m H) at high
  have tag : pole H=41 ∨ pole H=73 := by unfold pole; split <;> simp
  obtain ⟨s,w,odd,rep⟩ := Nat.exists_eq_two_pow_mul_odd (show u≠0 by omega)
  have part : 2^(s+4+3)=128*2^s := by
    rw [show s+4+3=7+s by omega,pow_add]; rfl
  have form : A (m H)=pole H+2^(s+4+3)*w := by rw [part,Nat.mul_assoc,←rep]; exact eq
  have wo := Nat.odd_iff.mp odd
  exact ⟨s+4,w,by omega,wo,form,(exact_prefix H (s+4) w big wo form).2⟩

end CollatzZeroDepth
