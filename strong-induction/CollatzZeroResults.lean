import CollatzZeroSmall0
import CollatzZeroSmall1
import CollatzZeroSmall2
import CollatzZeroSmall3
import CollatzZeroCases

namespace CollatzZeroResults
open CollatzStrongInduction CollatzZero CollatzOneOddIndex CollatzZeroStrata CollatzZeroSmall
open CollatzZeroLicenses CollatzNormalizedCatalogue CollatzPostRise CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem at3 : Stopped (h 3) (Q 3) (m 3) := Or.inl ⟨58,by decide +kernel⟩

theorem small_stop (H : ℕ) (lo : 3≤H) (hi : H<89) : Stopped (h H) (Q H) (m H) := by
  interval_cases H
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55
  · exact at56
  · exact at57
  · exact at58
  · exact at59
  · exact at60
  · exact at61
  · exact at62
  · exact at63
  · exact at64
  · exact at65
  · exact at66
  · exact at67
  · exact at68
  · exact at69
  · exact at70
  · exact at71
  · exact at72
  · exact at73
  · exact at74
  · exact at75
  · exact at76
  · exact at77
  · exact at78
  · exact at79
  · exact at80
  · exact at81
  · exact at82
  · exact at83
  · exact at84
  · exact at85
  · exact at86
  · exact at87
  · exact at88

theorem stopped_good (H : ℕ) (big : 3≤H) (cut : Small (Q H))
    (stop : Stopped (h H) (Q H) (m H)) : Good (Z (m H)) := by
  rcases stop with ⟨a,_,pos,small⟩|⟨k,a,b,kp,fit,_,_,hit⟩
  · exact (landing_good _ _).mpr (cut _ pos small)
  · obtain ⟨_,_,_,form,_⟩ := CollatzCrestCompanion.family_data H big
    change 3*Q H+1=2^(h H)*1 at form
    rw [Nat.mul_one] at form
    have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
    have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤2*k by omega)
    rw [pow_add] at pow
    have base := cut (mers (2*k)) (by dsimp [mers]; omega) (by dsimp [mers]; norm_num at pow; omega)
    have germ := (landing_good (2*k+3) _).mp base
    rw [normal_arrival] at germ
    exact (same hit).mpr germ

theorem selected_strata (H D W : ℕ) (big : 3≤H) (odd : W%2=1)
    (depth : A (m H)=pole H+2^(D+3)*W) (sel : Covered H D) (law : PriorAt H) : Good (Z (m H)) := by
  by_cases late : 89≤H
  · exact covered H D W late odd depth sel law
  · have cut : Small (Q H) := by
      rcases law with p|p
      · exact numerical_small p
      · have qpos := (CollatzCrestCompanion.family_data H big).2.1
        change Q H%6=1 at qpos
        exact seven_small (show Pay7 (Q H) from fun b l t => p b (by omega) t)
    exact stopped_good H big cut (small_stop H big (by omega))

theorem boundary_targets (H D n : ℕ) (big : 3≤H)
    (depth : A (m H)=pole H+2^(D+3)*(6*n+1))
    (choice : (H%2=0 ∧ D=8) ∨ (H%2≠0 ∧ D=13)) (law : PriorAt H) :
    Good (9*n+2) := by
  have odd : (6*n+1)%2=1 := by omega
  have covered : Covered H D := by unfold Covered; omega
  have gz := selected_strata H D _ big odd depth covered law
  have gw := (landing_good D _).mp gz
  rw [(exact_prefix H D _ big odd depth).2] at gw
  have next := (shortcut_good _).mp gw
  rw [shortcut,if_neg (by omega),show (3*(6*n+1)+1)/2=9*n+2 by omega] at next
  exact next

theorem final_license (d s : ℕ) (even : d%2=0) (form : 2^(3*s+2)=54*d+4)
    (source : Good (Z (s+2))) (law : CollatzOneOddDescent.Psi (12*d)) :
    Good (27*d+1) ∧ CollatzOneOddDescent.Psi (16*d) := by
  have e : landing (3*s+6) (27*(12*d)+17)=X (s+2)-2 := by
    rw [show 27*(12*d)+17=6*2^(3*s+2)-7 by omega]
    exact CollatzOneOddMersenne.smaller_antecedent s
  have ga : Good (27*(12*d)+17) := (landing_good (3*s+6) _).mpr (by rw [e]; exact source)
  have target := law ga
  have pair : landing 3 (27*(12*d)+16)=landing 1 (27*d+1) := by
    simp only [landing,shortcut]; split_ifs <;> omega
  have gn := (same pair).mp target
  refine ⟨gn,?_⟩
  intro _
  have four : landing 4 (27*(16*d)+16)=27*d+1 := by
    simp only [landing,shortcut]; split_ifs <;> omega
  exact (landing_good 4 _).mpr (by rw [four]; exact gn)

#print axioms selected_strata
#print axioms boundary_targets
#print axioms final_license
end CollatzZeroResults
