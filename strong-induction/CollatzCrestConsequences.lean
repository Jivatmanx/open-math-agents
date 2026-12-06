import CollatzCompanionBarrier

/-! The neighbor implication, its Mersenne specialization, and the precise
restriction on a last strictly smaller numerical visitor. -/
namespace CollatzCrestConsequences
open CollatzStrongInduction CollatzCrest CollatzHighCrest CollatzCrestDescent
open CollatzCrestCompanion CollatzCompanionBarrier CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem second_descent (q h u : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u)
    (prior : Below (rho (image q h u))) : Phi (image q h u) := by
  rcases phase_cases h u odd with ph|ph
  · rw [image,if_pos ph] at prior ⊢
    exact first_image q h u fit odd form prior
  · rw [image,if_neg (by omega)] at prior ⊢
    exact second_image q h u fit odd form ph prior

theorem companion_suffices (H t : ℕ) (large : 3≤H)
    (idx : first (Q H)=12*t+7) (law : Phi (companion (Q H))) :
    Good (27*t+16) ∧ Good (3*Q H) := by
  obtain ⟨fit,_,_,form,phase⟩ := family_data H large
  have high := ((mersenne H large).2.2.2.2.2 law)
  have eqv := upper_equiv (Q H) (E H) 1 fit (by decide) form
  rw [image,if_pos phase,idx] at eqv
  have y := eqv.mpr high
  exact ⟨(neighbor_states t).2 ▸ (landing_good 2 _).mp y,high⟩

theorem attains (H : ℕ) (large : 3≤H) :
    let c := companion (Q H)
    landing 4 (3*c)=landing 1 (mers (E H-1)) ∧ oddCount 4 (3*c)=2 ∧ rho c=9*Q H := by
  intro c
  obtain ⟨fit,el,res,form,phase⟩ := family_data H large
  obtain ⟨tag,id,_,rank,_,hit,_⟩ := comparison (Q H) _ 1 el res (by omega) (by decide) form phase
  have f : 2^(E H)=4*2^(E H-2) := by
    conv_lhs => rw [show E H=2+(E H-2) by omega,pow_add]
    rfl
  have qm : Q H%4=1 := by omega
  change 3*c+1=4*Q H at id
  have odd : c%6=1 := tag
  refine ⟨by simpa [CollatzRiseRoutes.U,mers,c] using hit,?_,rank⟩
  have a : shortcut (3*c)=6*Q H-1 := by rw [shortcut,if_neg (by omega)]; omega
  have b : shortcut (6*Q H-1)=9*Q H-1 := by rw [shortcut,if_neg (by omega)]; omega
  have v : shortcut (9*Q H-1)=(9*Q H-1)/2 := by rw [shortcut,if_pos (by omega)]
  simp only [oddCount,a,b,v]; omega

theorem proper_excess (H c a b : ℕ) (large : 3≤H) (tag : Eligible c) (small : c<Q H)
    (meet : (a≤E H ∧ landing b (3*c)=landing a (mers (E H))) ∨
      (a≤E H-1 ∧ landing b (3*c)=landing a (mers (E H-1)))) :
    a+H<oddCount b (3*c) := by
  obtain ⟨_,_,_,qf,_⟩ := family_data H large
  rcases meet with ⟨lo,hit⟩|⟨lo,hit⟩
  · apply CollatzMersenneShadow.counterfamily H a b (3*c) _ lo hit
    change 3*c<2^(E H)-1; omega
  · by_contra! excess
    have bound := (mersenne_half H c a b large tag lo hit excess).1
    have strict := (mersenne H large).1
    omega

end CollatzCrestConsequences
