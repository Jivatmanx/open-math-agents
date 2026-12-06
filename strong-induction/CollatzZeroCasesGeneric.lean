import CollatzZeroFunding
namespace CollatzZeroStrata
open CollatzStrongInduction CollatzZero CollatzZeroArms CollatzZeroRows
open CollatzZeroLicenses CollatzZeroNeighbours CollatzZeroExtraSources
open CollatzCrest CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Covered (H D : ℕ) :=
  (H%2=0 ∧ 7≤D) ∨ (H%2≠0 ∧ (D=4 ∨ D=7 ∨ D=8 ∨ D=9 ∨ 12≤D))

theorem covered_from_bank (H D W : ℕ) (big : 89≤H) (odd : W%2=1) (form : A (m H)=pole H+2^(D+3)*W)
    (which : Covered H D) (law : PriorAt H)
    (sources : Good (B (m H) 6 7) ∧ Good (B (m H) 5 10) ∧ Good (B (m H) 9 7)) : Good (Z (m H)) := by
  have h3 : 3≤H := by omega
  by_cases top : (H%2=0 ∧ 9≤D) ∨ (H%2≠0 ∧ 14≤D)
  · exact high H D W h3 form top law
  have f := family H h3
  have terminal := (exact_prefix H D W h3 odd form).2
  apply (landing_good D _).mpr
  rw [terminal]
  obtain ⟨g6,g5,g9⟩ := sources
  have cut := (common H h3 law).1
  have use (g : ℕ) (bound : g≤9) := easy H g h3 bound cut
  have next {n c t : ℕ} (src : Good (B (m H) n c))
      (hit : landing t (B (m H) n c)=(3*W+1)/2) : Good W := by
    apply (shortcut_good W).mpr
    rw [shortcut,if_neg (by omega),←hit]
    exact (landing_good _ _).mp src
  rcases which with ⟨ev,fit⟩|⟨od,fit⟩
  · rw [pole,if_pos ev] at form
    rcases (show D=7 ∨ D=8 by omega) with eq|eq <;> subst D <;> norm_num at form
    · obtain ⟨low,third⟩ := even7low _ _ f.1 odd form
      have hi := even7high _ _ f.1 odd form
      apply bracket_third W _ odd third
      · rw [←low]; exact (landing_good _ _).mp g5
      · rw [←hi]; exact (landing_good _ _).mp (use 5 (by decide))
    · exact next (use 4 (by decide)) (even8 _ _ f.1 odd form)
  · rw [pole,if_neg od] at form
    rcases (show D=4 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=12 ∨ D=13 by omega) with eq|eq|eq|eq|eq|eq <;>
      subst D <;> norm_num at form
    · exact next (use 0 (by decide)) (odd4 _ _ f.1 odd form)
    · exact next (use 2 (by decide)) (odd7 _ _ f.1 odd form)
    · apply bracket W odd
      · rw [←odd8low _ _ f.1 odd form]; exact (landing_good _ _).mp g5
      · rw [←odd8high _ _ f.1 odd form]; exact (landing_good _ _).mp (use 5 (by decide))
    · exact next (use 4 (by decide)) (odd9 _ _ f.1 odd form)
    · apply bracket W odd
      · rw [←odd12low _ _ f.1 odd form]; exact (landing_good _ _).mp g9
      · rw [←odd12high _ _ f.1 odd form]; exact (landing_good _ _).mp g6
    · exact next g6 (odd13 _ _ f.1 odd form)

end CollatzZeroStrata
