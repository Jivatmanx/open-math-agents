import CollatzZeroFunding
import CollatzZeroParameters
namespace CollatzZeroStrata
open CollatzStrongInduction CollatzZero CollatzZeroArms CollatzZeroRows
open CollatzZeroLicenses CollatzZeroNeighbours CollatzZeroExtraSources
open CollatzCrest CollatzTriplingCertificate CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem cut7 (n : ℕ) : n+1-7=n-6 := by omega
private theorem finiteDiff (a : ℕ) : 2*(a+1)-7=2*a-5 := by omega

theorem bank (H : ℕ) (big : 89≤H) (law : PriorAt H) :
    Good (B (m H) 6 7) ∧ Good (B (m H) 5 10) ∧ Good (B (m H) 9 7) := by
  have f := family H (by omega)
  have large : 56≤h H := by omega
  have h4 : 4≤H := by omega
  have split2 := power_split (h H) 1 2 (by decide) (by omega)
  change 2^(h H-1)=2*2^(h H-2) at split2
  obtain ⟨cut,pay⟩ := common H (by omega) law
  obtain ⟨J,a,u,jf,qj,ja,tag,ju,up⟩ := CollatzZeroParameters.data H big
  have g6 := minus_six a (Q H) tag (by rw [←ja]; exact qj) cut pay
  have gu := CollatzZeroNeighbours.minus_five u (Q H) up (by rw [←ju]; exact qj) cut
  have gs : Good (2^(h H-7)-5) := by
    rcases law with num|psi
    · exact (source128 H h4).1 num
    · exact (source128 H h4).2 psi
  have g43 : Good (2^(h H-2)-7) := (by rw [jf,ja,cut7]; exact g6)
  have g310 : Good (2^(h H-1)-7) := by
    rw [split2,jf,finiteDiff,ju]
    exact gu
  have x := (landing_good (3*(m H-2)) _).mp g43
  have y := (landing_good (1+3*(m H-2)) _).mp g310
  have z := (landing_good (3*(m H-4)+1) _).mp gs
  rw [lift43 _ _ f.1 f.2.1] at x
  rw [lift310 _ _ f.1 f.2.1] at y
  rw [lift77 _ _ f.1 f.2.1] at z
  exact ⟨x,y,z⟩

end CollatzZeroStrata
