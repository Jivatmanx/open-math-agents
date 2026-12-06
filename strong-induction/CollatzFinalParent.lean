import CollatzFinalMod
import CollatzFinalRows

namespace CollatzFinalParent
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzExactDepth CollatzFinalSigned
open CollatzFinalLift CollatzFinalRows CollatzFinalMod CollatzPostRise CollatzTriplingCertificate CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem pairProfile (s : ℕ) : landing (2*s) 2=2 ∧ oddCount (2*s) 2=s := by
  induction s with
  | zero => decide
  | succ s ih =>
    obtain ⟨v,p⟩ := clocks (2*s) 2 2
    rw [ih.1,show landing 2 2=2 by decide] at v
    rw [ih.1,ih.2,show oddCount 2 2=1 by decide] at p
    rw [show 2*(s+1)=2*s+2 by omega]; exact ⟨v,p⟩

theorem twoProfile (t : ℕ) : landing t 2=2-t%2 ∧ oddCount t 2=t/2 := by
  have h := pairProfile (t/2)
  rcases Nat.mod_two_eq_zero_or_one t with x|x
  · rw [x,Nat.sub_zero]; simpa only [show 2*(t/2)=t by omega] using h
  · obtain ⟨v,p⟩ := clocks (2*(t/2)) 1 2
    rw [h.1,show landing 1 2=1 by decide,show 2*(t/2)+1=t by omega] at v
    rw [h.1,h.2,show oddCount 1 2=0 by decide,Nat.add_zero,show 2*(t/2)+1=t by omega] at p
    rw [x];exact ⟨v,p⟩

def w (H : ℕ) := (X (K H)+12)/32

private theorem even_run (n u : ℕ) : oddCount n (2^n*u)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2^(n+1)*u=2*(2^n*u) by rw [pow_succ];ring,oddCount]
    simpa [shortcut] using ih

theorem five (H : ℕ) (tag : H%32=25) :
    X (K H)=32*w H-12 ∧ w H%4=3 ∧
    landing 5 (X (K H))=3*w H-1 ∧ landing 5 (X (K H-1))=9*w H-1 ∧
    oddCount 5 (X (K H))=1 := by
  have mod := residue 4 25 H 84 tag (by decide) (by decide +kernel)
  change X (K H)%128=84 at mod
  have form : X (K H)+12=32*w H := by dsimp [w];omega
  have kpos : 1≤K H := Nat.le_add_left 1 (3^H)
  have t := from_hit (K H) 0 12 5 (w H) 5 4 (by omega) (by decide) (by decide) (by decide) form
  have p := from_hit (K H) 1 12 5 (w H) 5 1 kpos (by decide) (by decide) (by decide) form
  simp only [Nat.sub_zero] at t
  refine ⟨by omega,by dsimp [w];omega,?_,?_,?_⟩ <;> norm_num at t p <;> omega

theorem exit (H ell z : ℕ) (tag : H%32=25) (odd : z%2=1)
    (split : 3*w H-1=2^ell*z) :
    2≤ell ∧ 2^(ell+8)*z=3^(E H+1)+29 ∧
    landing (5+ell) (X (K H))=z ∧
    landing (5+ell) (X (K H-1))=3^(1+ell/2)*z+(2-ell%2) ∧
    oddCount (5+ell) (X (K H))=1 := by
  obtain ⟨shape,wt,t,v,p⟩ := five H tag
  have lo : 2≤ell := by by_contra! b; interval_cases ell <;> norm_num at split <;> omega
  have h : E H=2*K H := by dsimp [E,K];omega
  have power := CollatzFirstCrossing.native_form (K H)
  have xp : 3^(E H+1)=3*(8*X (K H)+1) := by
    rw [h,pow_succ,pow_mul,show (3:ℕ)^2=9 by decide,←power];ring
  have size : 2^(ell+8)*z=3^(E H+1)+29 := by
    rw [xp,show 2^(ell+8)*z=256*(2^ell*z) by rw [pow_add];ring,←split];omega
  have zero := even_run ell z
  obtain ⟨tz,tp⟩ := clocks 5 ell (X (K H))
  rw [t,split,CollatzZero.halves] at tz
  rw [p,t,split,zero] at tp
  have vv := (clocks 5 ell (X (K H-1))).1
  rw [v,show 9*w H-1=2+2^ell*(3*z) by rw [show 2^ell*(3*z)=3*(2^ell*z) by ring];omega,
    landing_cylinder,(twoProfile ell).1,(twoProfile ell).2] at vv
  exact ⟨lo,size,tz,by rw [vv,pow_add];ring,tp⟩

theorem prior_arms (H : ℕ) (tag : H%32=25) (prior : Prior (Q H)) :
    Good (CollatzZero.Z (CollatzZero.m H)) ∧ Good (X (K H-1)) := by
  have lb := Nat.mod_le H 32; rw [tag] at lb
  let i := (H-1)/4
  have exp : H=4*i+1 := by dsimp [i];omega
  have mform : CollatzZero.m H=2+2*3^(4*i) := by
    dsimp only [CollatzZero.m,CollatzZero.h];rw [exp,pow_succ];omega
  have hit := CollatzOneOddMersenne.one_mod_four i
  change landing 5 (X (2+2*3^(4*i))-2)=landing 5 (X ((2+2*3^(4*i))+1)) at hit
  rw [←mform] at hit
  have fam := CollatzZero.family H (by omega)
  have eq : CollatzZero.h H=2*K H := by dsimp [CollatzZero.h,K];omega
  have ke : 3^H+1=K H := rfl
  have ga := catalogue H (by omega) prior (CollatzZero.m H+1) (by omega) (by omega)
  exact ⟨(same hit).mpr ga,catalogue H (by omega) prior (K H-1) (by omega) (by omega)⟩

theorem psi_iff (H : ℕ) (big : 3≤H) :
    let t := 2*(Q H-1)/3
    CollatzOneOddDescent.Psi t ↔ (Good (CollatzZero.Z (CollatzZero.m H)) → Good (X (K H))) := by
  intro t
  have f := CollatzZero.family H big
  obtain ⟨_,_,qt,qf,_⟩ := CollatzCrestCompanion.family_data H big
  have el : E H=3*(CollatzZero.m H-2)+2 := by change CollatzZero.h H=_;omega
  have lo : 27*t+17=6*2^(3*(CollatzZero.m H-2)+2)-7 := by rw [←el];dsimp [t];omega
  have hit := CollatzOneOddMersenne.smaller_antecedent (CollatzZero.m H-2)
  rw [←lo,show CollatzZero.m H-2+2=CollatzZero.m H by omega] at hit
  have co : 12*t+7=8*Q H-1 := by dsimp [t];omega
  have high := (CollatzCrestDescent.neighbor_states t).2
  rw [co] at high
  have hi := ((landing_good 2 _).trans ((congrArg Good high).to_iff)).symm.trans (license_target H big)
  change (Good (27*t+17) → Good (27*t+16)) ↔ _
  rw [show Good (27*t+17) ↔ Good (CollatzZero.Z (CollatzZero.m H)) from
    (landing_good _ _).trans ((congrArg Good hit).to_iff),hi]

end CollatzFinalParent
