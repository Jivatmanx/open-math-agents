import CollatzHighCrest

/-! A second strict reduction for the one-odd images. -/
namespace CollatzCrestDescent
open CollatzStrongInduction CollatzRiseRoutes CollatzCrest CollatzHighCrest
set_option autoImplicit false
set_option maxHeartbeats 4500000

def Below (R : ℕ) := ∀ c, Eligible c → rho c<R → Phi c
def C (k q : ℕ) := 2^k*(3*q+1)-57
def D (q : ℕ) := 2*(3*q+1)-43

theorem restrict {a b : ℕ} (prior : Below b) (le : a≤b) : Below a :=
  fun c el lt => prior c el (lt.trans_le le)

private theorem big_base (q h u : ℕ) (fit : 16≤h) (pos : 0<u) (form : 3*q+1=2^h*u) :
    1024≤q ∧ q%4=1 := by
  have hp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
  have up := Nat.mul_le_mul_left (2^h) pos
  have scale : 2^h*u=4*(2^(h-2)*u) := by
    conv_lhs => rw [show h=2+(h-2) by omega,pow_add]
    ring
  norm_num at hp; omega

theorem c_rank (q k : ℕ) (size : 1024≤q) (qm : q%4=1)
    (choice : k=0 ∨ k=4 ∨ k=6 ∨ k=8) :
    Eligible (C k q) ∧ height (C k q)=1 ∧ 2*rho (C k q)+510=9*(2^k*(3*q+1)) := by
  have tag : (C k q)%12=7 := by
    rcases choice with rfl|rfl|rfl|rfl <;> dsimp only [C] <;> norm_num <;> omega
  obtain ⟨el,hh,num⟩ := one_rank _ tag
  refine ⟨el,hh,?_⟩
  rw [num]
  rcases choice with rfl|rfl|rfl|rfl <;> dsimp only [C] <;> norm_num <;> omega

private theorem get_c (q k R : ℕ) (sz : 1024≤q) (qm : q%4=1)
    (choice : k=0 ∨ k=4 ∨ k=6 ∨ k=8) (room : 9*(2^k*(3*q+1))≤2*R)
    (prior : Below R) : Phi (C k q) := by
  obtain ⟨el,_,rk⟩ := c_rank q k sz qm choice
  exact prior _ el (by omega)

theorem four_step (j k h q u : ℕ) (pos : 0<u) (fit : 9≤j) (idx : j+11=h+k)
    (form : 3*q+1=2^h*u) (law : Phi (C k q)) : Good (U j u) → Good (U (j+4) u) := by
  have id : gate (j+11) u 57=C k q := by rw [gate,idx,pow_shift,←form]; rfl
  have go := use_gate (j+11) u 57 9 11 1 8 pos seed57 (by omega) (by omega) (id.symm ▸ law)
  simpa only [show j+11-11=j by omega,show j+11-8+1=j+4 by omega] using go

private theorem low_u (h u q : ℕ) (_pos : 0<u) (fit : 16≤h) (form : 3*q+1=2^h*u) :
    Eligible (U (h-3) u) ∧ U (h-3) u<q ∧ rho (U (h-3) u)<3*q+1 := by
  have s : 2^h*u=8*(2^(h-3)*u) := by
    conv_lhs => rw [show h=3+(h-3) by omega,pow_add]
    ring
  have f : 2^(h-3)*u=4*(2^(h-5)*u) := by
    conv_lhs => rw [show h-3=2+(h-5) by omega,pow_add]
    ring
  have t : (U (h-3) u)%12=7 := by dsimp [U]; omega
  obtain ⟨el,_,r⟩ := one_rank _ t
  dsimp only [U] at r ⊢; exact ⟨el,by omega,by omega⟩

theorem phase_one (h u q : ℕ) (fit : 16≤h) (pos : 0<u) (form : 3*q+1=2^h*u)
    (phase : (3^h*u)%4=1) (prior : Below (288*(3*q+1)))
    (known : Good (U (h-7) u)) : Good (U h u) := by
  obtain ⟨sz,qm⟩ := big_base q h u fit pos form
  have a := four_step (h-7) 4 h q u pos (by omega) (by omega) form
    (get_c q 4 _ sz qm (by decide) (by norm_num; omega) prior) known
  rw [show h-7+4=h-3 by omega] at a
  obtain ⟨el,_,small⟩ := low_u h u q pos fit form
  have lower := down_good (h-4) u pos (by omega)
    (by rw [show h-4+1=h-3 by omega]; exact prior _ el (by omega))
    (by rwa [show h-4+1=h-3 by omega])
  have tag5 := three_back h 5 u (by omega)
  rw [phase,show 3^5%4=3 by decide] at tag5
  have m5 := (pair_good (h-5) u pos (by omega)).mpr
    (by rwa [show h-5+1=h-4 by omega])
  have out := four_step (h-5) 6 h q u pos (by omega) (by omega) form
    (get_c q 6 _ sz qm (by decide) (by norm_num; omega) prior) m5
  rw [show h-5+4=h-1 by omega] at out
  have tag1 := three_back h 1 u (by omega)
  rw [phase,show 3^1%4=3 by decide] at tag1
  have endp := (pair_good (h-1) u pos (by omega)).mp out
  rwa [show h-1+1=h by omega] at endp

theorem from_eleven (h u q : ℕ) (fit : 20≤h) (pos : 0<u) (form : 3*q+1=2^h*u)
    (prior : Below (1152*(3*q+1))) (known : Good (U (h-11) u)) : Good (U (h+1) u) := by
  obtain ⟨sz,qm⟩ := big_base q h u (by omega) pos form
  have a := four_step (h-11) 0 h q u pos (by omega) (by omega) form
    (get_c q 0 _ sz qm (by decide) (by norm_num; omega) prior) known
  rw [show h-11+4=h-7 by omega] at a
  have b := four_step (h-7) 4 h q u pos (by omega) (by omega) form
    (get_c q 4 _ sz qm (by decide) (by norm_num; omega) prior) a
  rw [show h-7+4=h-3 by omega] at b
  have c := four_step (h-3) 8 h q u pos (by omega) (by omega) form
    (get_c q 8 _ sz qm (by decide) (by norm_num; omega) prior) b
  rwa [show h-3+4=h+1 by omega] at c

theorem d_rank (q h u : ℕ) (fit : 25≤h) (form : 3*q+1=2^h*u) :
    Eligible (D q) ∧ height (D q)=7 ∧ rho (D q)<103*(3*q+1) := by
  let v := 2^(h-6)*u
  have sp : 2^h*u=64*v := by
    conv_lhs => rw [show h=6+(h-6) by omega,pow_add]
    dsimp [v]; ring
  have ev : v=2*(2^(h-7)*u) := by
    dsimp [v]; conv_lhs => rw [show h-6=1+(h-7) by omega,pow_add]
    ring
  have de : 3*D q+1=2^7*(3*v-1) := by dsimp only [D]; norm_num; omega
  have r := identified (D q) 7 (3*v-1) (Nat.odd_iff.mpr (by omega)) de
  refine ⟨by dsimp [D,Eligible]; omega,r.1,?_⟩
  rw [r.2.2]; norm_num; omega

theorem first_image (q h u : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u)
    (prior : Below (rho (first q))) : Phi (first q) := by
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have amount := (one_rank (first q) (by unfold first; omega)).2.2
  change 2*rho (first q)=9*(6144*q+1639)+3 at amount
  have pri : Below (1152*(3*q+1)) := restrict prior (by omega)
  intro g
  obtain ⟨_,lo,hi⟩ := first_arms q h u fit pos form
  have known := (same lo).mp g
  apply (same hi).mpr
  rcases phase_cases h u odd with ph|ph
  · exact phase_one h u q (by omega) pos form ph (restrict pri (by omega)) known
  · obtain ⟨sz,qm⟩ := big_base q h u (by omega) pos form
    have c := four_step (h-7) 4 h q u pos (by omega) (by omega) form
      (get_c q 4 _ sz qm (by decide) (by norm_num; omega) pri) known
    rw [show h-7+4=h-3 by omega] at c
    have d := four_step (h-3) 8 h q u pos (by omega) (by omega) form
      (get_c q 8 _ sz qm (by decide) (by norm_num; omega) pri) c
    rw [show h-3+4=h+1 by omega] at d
    exact (pair_good h u pos ph).mpr d

theorem second_image (q h u : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u)
    (phase : (3^h*u)%4=3) (prior : Below (rho (second q))) : Phi (second q) := by
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have amount := (one_rank (second q) (by unfold second; omega)).2.2
  change 2*rho (second q)=9*(12288*q+3823)+3 at amount
  have pri : Below (1152*(3*q+1)) := restrict prior (by omega)
  intro g
  obtain ⟨_,lo,hi⟩ := second_arms q h u fit pos form
  have known := (same lo).mp g
  apply (same hi).mpr
  have tag6 := three_back h 6 u (by omega)
  rw [phase,show 3^6%4=1 by decide] at tag6
  have g5 := (pair_good (h-6) u pos (by omega)).mp known
  rw [show h-6+1=h-5 by omega] at g5
  obtain ⟨el,_,rk⟩ := d_rank q h u fit form
  have law := pri _ el (by omega : rho (D q)<1152*(3*q+1))
  have id : gate (h+1) u 43=D q := by rw [gate,pow_shift,←form]; rfl
  have back := use_gate (h+1) u 43 1 6 12 14 pos seed43 (by omega) (by omega) (id.symm ▸ law)
  rw [show h+1-6=h-5 by omega,show h+1-14+1=h-12 by omega] at back
  have tag12 := three_back h 12 u (by omega)
  rw [phase,show 3^12%4=1 by decide] at tag12
  have g11 := (pair_good (h-12) u pos (by omega)).mp (back g5)
  rw [show h-12+1=h-11 by omega] at g11
  exact from_eleven h u q (by omega) pos form pri g11

theorem neighbor_states (t : ℕ) :
    landing 2 (12*t+7)=27*t+17 ∧ landing 2 (3*(12*t+7))=27*t+16 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem neighbors (q h u t : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u)
    (image_eq : first q=12*t+7) (prior : Below (rho (first q))) :
    Good (27*t+17) → Good (27*t+16) := by
  have eq := neighbor_states t
  rw [←image_eq] at eq
  intro g
  have lo := (landing_good 2 (first q)).mpr (eq.1.symm ▸ g)
  exact eq.2 ▸ (landing_good 2 _).mp (first_image q h u fit odd form prior lo)

/-- A failure minimal in the crest has initial exponent at most nineteen. -/
theorem refined_least_failure (q : ℕ) (el : Eligible q) (failure : ¬Phi q)
    (prior : Below (rho q)) : height q≤19 := by
  by_contra! fit
  let h := height q
  let u := core q
  have hh : 20≤h := by dsimp [h]; omega
  obtain ⟨odd,form⟩ := parts q
  change Odd u at odd
  change 3*q+1=2^h*u at form
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have powlt := growth_cmp 1152 20 h (by decide +kernel) hh
  have mass : 1152*(3*q+1)<rho q := by
    rw [form,(identified q h u odd form).2.2]
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right powlt pos
  have sub := restrict prior mass.le
  obtain ⟨tag0,form0,_,_⟩ := previous_data q h u el (by omega) form
  have lt0 := (previous_rank q h u el (by omega) odd form).2
  apply failure
  intro g
  have target : U h u=3*q := by unfold U; omega
  rw [←target]
  rcases phase_cases h u odd with ph|ph
  · have g6 := previous_good q h u el (by omega) form g (prior _ tag0 lt0)
    have b := three_back h 7 u (by omega)
    rw [ph,show 3^7%4=3 by decide] at b
    have adj := pair_good (h-7) u pos (by omega)
    rw [show h-7+1=h-6 by omega] at adj
    exact phase_one h u q (by omega) pos form ph (restrict sub (by omega)) (adj.mpr g6)
  · have gu : Good u := lower_clock q h u el (by omega) form ▸ (landing_good h q).mp g
    have g0 := (landing_good (h-6) (previous q)).mpr ((lower_clock _ _ _ tag0 (by omega) form0).symm ▸ gu)
    have tag00 := (previous_data (previous q) (h-6) u tag0 (by omega) form0).1
    have lt00 := (previous_rank (previous q) (h-6) u tag0 (by omega) odd form0).2
    have g12 := previous_good (previous q) (h-6) u tag0 (by omega) form0 g0 (prior _ tag00 (lt00.trans lt0))
    rw [show h-6-6=h-12 by omega] at g12
    have b := three_back h 12 u (by omega)
    rw [ph,show 3^12%4=1 by decide] at b
    have g11 := (pair_good (h-12) u pos (by omega)).mp g12
    rw [show h-12+1=h-11 by omega] at g11
    exact (pair_good h u pos ph).mpr (from_eleven h u q hh pos form sub g11)

end CollatzCrestDescent
