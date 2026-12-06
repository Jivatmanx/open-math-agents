import CollatzCrestTools

/-! The seven-exponent reduction and the rank order for eligible triplings. -/
namespace CollatzHighCrest
open CollatzStrongInduction CollatzRiseRoutes CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 3500000

def previous (q : ℕ) := (q-21)/64
def first (q : ℕ) := 6144*q+1639
def second (q : ℕ) := 12288*q+3823
def image (q h u : ℕ) := if (3^h*u)%4=1 then first q else second q

theorem pow_shift (h k u : ℕ) : 2^(h+k)*u=2^k*(2^h*u) := by rw [pow_add]; ring
theorem three_back (h k u : ℕ) (fit : k≤h) :
    (3^h*u)%4=(((3^(h-k)*u)%4)*(3^k%4))%4 := by
  have eq : 3^h*u=(3^(h-k)*u)*3^k := by
    conv_lhs => rw [show h=(h-k)+k by omega,pow_add]
    ring
  rw [eq,Nat.mul_mod]

theorem previous_data (q h u : ℕ) (el : Eligible q) (fit : 7≤h)
    (form : 3*q+1=2^h*u) :
    Eligible (previous q) ∧ 3*previous q+1=2^(h-6)*u ∧
      q=64*previous q+21 ∧ previous q<q := by
  have split : 2^h*u=64*(2^(h-6)*u) := by
    conv_lhs => rw [show h=6+(h-6) by omega,pow_add]
    ring
  have even : 2^(h-6)*u=2*(2^(h-7)*u) := by
    conv_lhs => rw [show h-6=1+(h-7) by omega,pow_add]
    ring
  dsimp only [Eligible,previous] at *; omega

theorem previous_good (q h u : ℕ) (el : Eligible q) (fit : 7≤h) (form : 3*q+1=2^h*u)
    (g : Good q) (law : Phi (previous q)) : Good (U (h-6) u) := by
  obtain ⟨tag,eq,_,_⟩ := previous_data q h u el fit form
  have gu : Good u := lower_clock q h u el (by omega) form ▸ (landing_good h q).mp g
  have prev := (landing_good (h-6) (previous q)).mpr
    ((lower_clock _ _ _ tag (by omega) eq).symm ▸ gu)
  have out := law prev
  rwa [show U (h-6) u=3*previous q by unfold U; omega]

theorem previous_rank (q h u : ℕ) (el : Eligible q) (fit : 7≤h) (odd : Odd u)
    (form : 3*q+1=2^h*u) :
    729*rho (previous q)=rho q ∧ rho (previous q)<rho q := by
  have eq := (previous_data q h u el fit form).2.1
  rw [(identified _ _ _ odd eq).2.2,(identified _ _ _ odd form).2.2]
  have rep : 3^h*u=729*(3^(h-6)*u) := by
    conv_lhs => rw [show h=6+(h-6) by omega,pow_add]
    ring
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have nonzero : 0<3^(h-6)*u := by positivity
  omega

theorem first_arms (q h u : ℕ) (fit : 25≤h) (pos : 0<u) (form : 3*q+1=2^h*u) :
    first q=gate ((h-7)+18) u 409 ∧
    landing 34 (first q)=landing 16 (U (h-7) u) ∧
    landing 15 (3*first q)=landing 4 (U h u) := by
  have id : gate (h+11) u 409=first q := by
    unfold gate first; rw [pow_shift,←form]; norm_num; omega
  have hits := arms (h+11) u 409 16 18 3 12 pos seed409 (by omega) (by omega)
  rw [id,show h+11-18=h-7 by omega,show h+11-12+1=h by omega] at hits
  exact ⟨by rw [show h-7+18=h+11 by omega,id],hits⟩

theorem second_arms (q h u : ℕ) (fit : 25≤h) (pos : 0<u) (form : 3*q+1=2^h*u) :
    second q=gate ((h-6)+18) u 273 ∧
    landing 35 (second q)=landing 17 (U (h-6) u) ∧
    landing 16 (3*second q)=landing 5 (U (h+1) u) := by
  have id : gate (h+12) u 273=second q := by
    unfold gate second; rw [pow_shift,←form]; norm_num; omega
  have hits := arms (h+12) u 273 17 18 4 12 pos seed273 (by omega) (by omega)
  rw [id,show h+12-18=h-6 by omega,show h+12-12+1=h+1 by omega] at hits
  exact ⟨by rw [show h-6+18=h+12 by omega,id],hits⟩

theorem phase_cases (h u : ℕ) (odd : Odd u) : (3^h*u)%4=1 ∨ (3^h*u)%4=3 := by
  have ob := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=h)).mul odd)
  omega

theorem lower_equiv (q h u : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u) :
    Good (image q h u) ↔ Good (U (h-6) u) := by
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  rcases phase_cases h u odd with phase|phase
  · rw [image,if_pos phase]
    have tag := three_back h 7 u (by omega)
    rw [phase,show 3^7%4=3 by decide] at tag
    have adj := pair_good (h-7) u pos (by omega)
    rw [show h-7+1=h-6 by omega] at adj
    exact (same (first_arms q h u fit pos form).2.1).trans adj
  · rw [image,if_neg (by omega)]
    exact same (second_arms q h u fit pos form).2.1

theorem upper_equiv (q h u : ℕ) (fit : 25≤h) (odd : Odd u) (form : 3*q+1=2^h*u) :
    Good (3*image q h u) ↔ Good (3*q) := by
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have shape : U h u=3*q := by unfold U; omega
  rw [←shape]
  rcases phase_cases h u odd with phase|phase
  · rw [image,if_pos phase]
    exact same (first_arms q h u fit pos form).2.2
  · rw [image,if_neg (by omega)]
    exact (same (second_arms q h u fit pos form).2.2).trans (pair_good h u pos phase).symm

theorem local_reduction (q h u : ℕ) (el : Eligible q) (fit : 25≤h) (odd : Odd u)
    (form : 3*q+1=2^h*u) (laws : Phi (previous q) ∧ Phi (image q h u)) : Phi q := by
  intro g
  have lower := previous_good q h u el (by omega) form g laws.1
  exact (upper_equiv q h u fit odd form).mp
    (laws.2 ((lower_equiv q h u fit odd form).mpr lower))

theorem growth_cmp (A n h : ℕ) (base : A*2^n<3^n) (fit : n≤h) : A*2^h<3^h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right base (by positivity : 0<(2:ℕ)^k)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))

theorem rank_order (q h u : ℕ) (el : Eligible q) (fit : 25≤h) (odd : Odd u)
    (form : 3*q+1=2^h*u) :
    Eligible (previous q) ∧ rho (previous q)<rho q ∧
    (image q h u)%12=7 ∧ q < image q h u ∧ height (image q h u)=1 ∧
    rho (image q h u)<18432*(2^h*u) ∧ 18432*(2^h*u)<rho q := by
  have tag : (image q h u)%12=7 := by unfold image first second; split <;> omega
  have small : q < image q h u := by unfold image first second; split <;> omega
  have top := one_rank _ tag
  have limit := growth_cmp 18432 25 h (by decide +kernel) fit
  have pos : 0<u := by have := Nat.odd_iff.mp odd; omega
  have large := Nat.mul_lt_mul_of_pos_right limit pos
  refine ⟨(previous_data q h u el (by omega) form).1,(previous_rank q h u el (by omega) odd form).2,
    tag,small,top.2.1,?_,?_⟩
  · have bound : image q h u≤12288*q+3823 := by unfold image first second; split <;> omega
    rw [←form]; have r := top.2.2; omega
  · rw [(identified q h u odd form).2.2]; simpa [Nat.mul_assoc] using large

theorem least_failure (q : ℕ) (el : Eligible q) (fail : ¬Phi q)
    (prior : ∀ c, Eligible c → rho c<rho q → Phi c) : height q≤24 := by
  by_contra! large
  obtain ⟨odd,form⟩ := parts q
  obtain ⟨r,rlt,tag,_,_,lo,hi⟩ := rank_order q _ _ el (by omega) odd form
  exact fail (local_reduction q _ _ el (by omega) odd form
    ⟨prior _ r rlt,prior _ (one_rank _ tag).1 (lo.trans hi)⟩)

/-- Under the numerical prior the lower arm follows from G(q). -/
theorem numerical_lower (q h u : ℕ) (el : Eligible q) (fit : 25≤h) (odd : Odd u)
    (form : 3*q+1=2^h*u) (prior : CollatzTriplingCertificate.Prior q) (g : Good q) :
    Good (image q h u) := by
  obtain ⟨tag,_,_,lt⟩ := previous_data q h u el (by omega) form
  exact (lower_equiv q h u fit odd form).mpr (previous_good q h u el (by omega) form g (prior _ lt tag))

end CollatzHighCrest
