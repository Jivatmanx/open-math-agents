import CollatzCrestDescent

/-! A single low-rank cofactor for the prescribed Mersenne family. -/
namespace CollatzCrestCompanion
open CollatzStrongInduction CollatzCrest CollatzHighCrest CollatzRiseRoutes
open CollatzCrestDescent
set_option autoImplicit false
set_option maxHeartbeats 3000000

def companion (q : ℕ) := (4*q-1)/3

theorem comparison (q h u : ℕ) (el : Eligible q) (res : q%9=1) (fit : 2≤h) (pos : 0<u)
    (form : 3*q+1=2^h*u) (phase : (3^h*u)%4=1) :
    Eligible (companion q) ∧ 3*companion q+1=4*q ∧ height (companion q)=2 ∧
    rho (companion q)=9*q ∧ landing 2 (companion q)=q ∧
    landing 4 (3*companion q)=landing 1 (U (h-1) u) ∧ (Phi (companion q) ↔ Phi q) := by
  have tagq : q%6=1 := el
  have cid : 3*companion q+1=4*q := by dsimp [companion]; omega
  have tag : Eligible (companion q) := by dsimp [Eligible,companion]; omega
  have rank := identified (companion q) 2 q (Nat.odd_iff.mpr (by omega)) (by simpa only [show 2^2=4 by decide] using cid)
  have f : 2^h*u=4*(2^(h-2)*u) := by
    conv_lhs => rw [show h=2+(h-2) by omega,pow_add]
    ring
  have f' : 2^h*u=2*(2^(h-1)*u) := by
    conv_lhs => rw [show h=1+(h-1) by omega,pow_add]
    ring
  have qm : q%4=1 := by omega
  have co : (companion q)%2=1 := by dsimp [Eligible] at tag; omega
  have low : landing 2 (companion q)=q := by
    simp only [landing,shortcut]; split_ifs <;> omega
  have high : landing 4 (3*companion q)=landing 1 (U (h-1) u) := by
    have s1 : shortcut (3*companion q)=6*q-1 := by rw [shortcut,if_neg (by omega)]; omega
    have s2 : shortcut (6*q-1)=9*q-1 := by rw [shortcut,if_neg (by omega)]; omega
    have s3 : shortcut (9*q-1)=(9*q-1)/2 := by rw [shortcut,if_pos (by omega)]
    have s4 : shortcut ((9*q-1)/2)=(9*q-1)/4 := by rw [shortcut,if_pos (by omega)]; omega
    have su : shortcut (U (h-1) u)=(9*q-1)/4 := by
      rw [U,shortcut,if_neg (by omega)]; omega
    simp only [landing,s1,s2,s3,s4,su]
  have p := three_back h 1 u (by omega)
  rw [phase,show 3^1%4=3 by decide] at p
  have adj := pair_good (h-1) u pos (by omega)
  rw [show h-1+1=h by omega,show U h u=3*q by dsimp [U]; omega] at adj
  have lc : Good (companion q) ↔ Good q := by rw [landing_good 2 (companion q),low]
  have hc := (same high).trans adj
  refine ⟨tag,cid,rank.1,?_,low,high,?_⟩
  · exact rank.2.2
  · unfold Phi; rw [lc,hc]

theorem family_data (H : ℕ) (large : 3≤H) :
    let h := CollatzPostRise.E H
    let q := CollatzPostRise.Q H
    25≤h ∧ Eligible q ∧ q%9=1 ∧ 3*q+1=2^h*1 ∧ (3^h*1)%4=1 := by
  intro h q
  obtain ⟨shape,_,_,co⟩ := CollatzPostRise.unit_spec H (by omega)
  change 2^(h-2)=1+3^(H+1)*CollatzPostRise.U H at shape
  change q=4*3^H*CollatzPostRise.U H+1 at co
  have big := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) large
  have hf : h=2*(3^H+1) := by dsimp [h,CollatzPostRise.E]; omega
  have fit : 25≤h := by norm_num at big; omega
  have lo : 3^H=9*3^(H-2) := by
    conv_lhs => rw [show H=2+(H-2) by omega,pow_add]
    rfl
  have mult : q=36*(3^(H-2)*CollatzPostRise.U H)+1 := by rw [co,lo]; ring
  have bin : 2^h=4*2^(h-2) := by
    conv_lhs => rw [show h=2+(h-2) by omega,pow_add]
    rfl
  have form : 3*q+1=2^h*1 := by rw [co,bin,shape,pow_succ]; ring
  have mod := (by decide : 3^2 ≡ 1 [MOD 4]).pow (3^H+1)
  change (3^2)^(3^H+1)%4=1^(3^H+1)%4 at mod
  rw [one_pow,←pow_mul,←hf] at mod
  refine ⟨fit,by dsimp [Eligible]; omega,by omega,form,by simpa using mod⟩

theorem mersenne (H : ℕ) (large : 3≤H) :
    let q := CollatzPostRise.Q H
    let c := companion q
    q<c ∧ height c=2 ∧ rho c=9*q ∧ rho c<rho (first q) ∧
    (Phi c ↔ Phi q) ∧ (Phi c → Good (3*q)) := by
  intro q c
  obtain ⟨fit,el,tag,form,phase⟩ := family_data H large
  obtain ⟨_,id,hc,rc,_,_,equiv⟩ := comparison q _ 1 el tag (by omega) (by decide) form phase
  have root := lower_clock q _ 1 el (by omega) form
  have gq := (landing_good _ _).mpr (root.symm ▸ good_one)
  have cost := (one_rank (first q) (by unfold first; omega)).2.2
  change 2*rho (first q)=9*(6144*q+1639)+3 at cost
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
  change 3*q+1=2^(CollatzPostRise.E H)*1 at form
  have sz : 1<q := by norm_num at p; omega
  refine ⟨?_,hc,rc,?_,equiv,fun law => equiv.mp law gq⟩
  · dsimp only [c]; omega
  · change rho (companion q)<rho (first q); rw [rc]; omega

end CollatzCrestCompanion
