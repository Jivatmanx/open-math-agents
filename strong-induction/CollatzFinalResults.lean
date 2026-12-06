import CollatzFinalFirst
import CollatzFinalReplay
import CollatzFinalSecondRise
import CollatzFinalBits

namespace CollatzFinalResults
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzExactDepth CollatzFinalSigned
open CollatzFinalLift CollatzFinalRows CollatzFinalFirst CollatzFinalMod CollatzFinalParent
open CollatzPostRise CollatzTriplingCertificate CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2048

def Succeeded (H : ℕ) := Good (3*Q H) ∧ Phi (8*Q H-1) ∧
  CollatzOneOddDescent.Psi (2*(Q H-1)/3)

theorem finish (H : ℕ) (big : 3≤H) (g : Good (X (K H))) : Succeeded H :=
  ⟨(q_target H big).mpr g,fun _ => (license_target H big).mpr g,(psi_iff H big).mpr (fun _ => g)⟩

theorem row1_exact (H : ℕ) (tag : H%2^40=236031769657) :
    ∃ r w, w%2=1 ∧ X (K H)+6787109676=2^r*w ∧ Result H 6787109676 35 42 r w := by
  have lb := Nat.mod_le H (2^40);rw [tag] at lb
  obtain ⟨r,w,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show X (K H)+6787109676≠0 by omega)
  exact ⟨r,w,Nat.odd_iff.mp odd,eq,first_row H r w (by omega) tag (Nat.odd_iff.mp odd) eq⟩

theorem row2_exact (H : ℕ) (tag : H%2^43=6005022886504) :
    ∃ r w, w%2=1 ∧ X (K H)+6033972566=2^r*w ∧ Result H 6033972566 36 45 r w := by
  have lb := Nat.mod_le H (2^43);rw [tag] at lb
  obtain ⟨r,w,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show X (K H)+6033972566≠0 by omega)
  exact ⟨r,w,Nat.odd_iff.mp odd,eq,second_row H r w (by omega) tag (Nat.odd_iff.mp odd) eq⟩

theorem immediate_success (H ell z d : ℕ) (tag : H%32=25) (fit : d<K H) (early : 5≤d)
    (odd : z%2=1) (f : 3*w H-1=2^ell*z) (test : CollatzFinalInstant.Instant ell d)
    (prior : Prior (Q H)) : Succeeded H := by
  have lb := Nat.mod_le H 32;rw [tag] at lb
  apply finish H (by omega)
  exact source_good H d _ (by omega) early fit (CollatzFinalInstant.stop H ell z d tag fit odd f test).2.2 prior

theorem actual25 (H : ℕ) (tag : H%2^504=25) (prior : Prior (Q H)) :
    ∃ z, z%2=1 ∧ 4096*z=3^(E H+1)+29 ∧
      landing 497 z=landing 506 (X (K H-14)) ∧ Succeeded H := by
  have lb := Nat.mod_le H (2^504);rw [tag] at lb
  have size := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) lb
  have fit : 14<K H := by dsimp [K];norm_num at size;omega
  have sub : H%256=25 := by
    calc H%256=(H%2^504)%256 := (Nat.mod_mod_of_dvd H
      (pow_dvd_pow 2 (by decide : 8≤504) : 2^8∣2^504)).symm
         _=25 := by rw [tag]
  have cls : H%32=25 := by omega
  have res := residue 7 25 H 852 sub (by decide) (by decide +kernel)
  change X (K H)%1024=852 at res
  let u := X (K H)/1024
  let z := 5+6*u
  have wf : w H=27+32*u := by dsimp [w,u]; omega
  have ze : 3*w H-1=2^4*z := by rw [wf];dsimp [z];omega
  have odd : z%2=1 := by dsimp [z];omega
  obtain ⟨_,nf,arrive,_,_⟩ := exit H 4 z cls odd ze
  have early := (CollatzFinalReplay.h25 H tag).1
  have clocksZ := (clocks 9 497 (X (K H))).1
  change landing 506 (X (K H))=landing 497 (landing 9 (X (K H))) at clocksZ
  rw [arrive] at clocksZ
  exact ⟨z,odd,nf,clocksZ.symm.trans early.1,
    finish H (by omega) (source_good H 14 506 (by omega) (by decide) fit early prior)⟩

#print axioms row1_exact
#print axioms row2_exact
#print axioms immediate_success
#print axioms actual25
#print axioms CollatzFinalExitDecision.at_next_iff
#print axioms CollatzFinalBits.difference
end CollatzFinalResults
