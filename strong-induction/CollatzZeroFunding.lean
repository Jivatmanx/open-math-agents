import CollatzZeroExtraSources
import CollatzZeroBracket
import CollatzZeroTernary
import CollatzZeroPsi
import CollatzZeroNum

/-! Certified sources and exact-depth branches under the two separate priors. -/
namespace CollatzZeroStrata
open CollatzStrongInduction CollatzZero CollatzZeroArms CollatzZeroRows
open CollatzZeroLicenses CollatzZeroNeighbours CollatzZeroExtraSources
open CollatzCrest CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 3000000

def PriorAt (H : ℕ) := Prior (Q H) ∨ Pay7 (8*Q H-1)

theorem common (H : ℕ) (big : 3≤H) (law : PriorAt H) :
    Small (Q H) ∧ Pay7 (Q H) := by
  obtain ⟨_,el,_,_,_⟩ := CollatzCrestCompanion.family_data H big
  change Q H%6=1 at el
  cases law with
  | inl num => exact ⟨numerical_small num,numerical_seven num⟩
  | inr psi =>
    have p : Pay7 (Q H) := fun b lt t => psi b (by omega) t
    exact ⟨seven_small p,p⟩

theorem high (H D W : ℕ) (big : 3≤H) (form : A (m H)=pole H+2^(D+3)*W)
    (branch : (H%2=0 ∧ 9≤D) ∨ (H%2≠0 ∧ 14≤D)) (law : PriorAt H) :
    Good (Z (m H)) := by
  have f := family H big
  have large : 56≤h H := by omega
  obtain ⟨_,_,tag,formH,_⟩ := CollatzCrestCompanion.family_data H big
  change 3*Q H+1=2^(h H)*1 at formH
  rw [Nat.mul_one] at formH
  rcases branch with ⟨ev,fit⟩|⟨od,fit⟩
  · obtain ⟨z,b⟩ := even9_family H D W big ev fit form
    apply (same (z.trans b.symm)).mpr
    rcases law with law|law
    · exact (numerical_root _ _ large formH tag law).2.2.2.2
    · exact local_root _ _ large formH law
  · obtain ⟨z,b⟩ := odd14_family H D W big od fit form
    obtain ⟨_,_,p,l⟩ := cutoff_inputs _ _ large formH
    exact (same (z.trans b.symm)).mpr ((common H big law).1 _ p l)

theorem easy (H g : ℕ) (big : 3≤H) (small : g≤9) (cut : Small (Q H)) :
    Good (B (m H) g 1) := by
  have f := family H big
  let n := 2*m H+2-g
  have pos : 1≤n := by dsimp [n]; omega
  have fit : n+9≤h H := by dsimp [n]; omega
  have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) pos
  obtain ⟨_,_,_,form,_⟩ := CollatzCrestCompanion.family_data H big
  change 3*Q H+1=2^(h H)*1 at form
  rw [pow_add] at bound
  have root := cut (2^n-1) (by omega) (by norm_num at bound form; omega)
  have use := (odd_run n 1 (by decide)).mp
  simp only [Nat.mul_one] at use
  exact use root

end CollatzZeroStrata
