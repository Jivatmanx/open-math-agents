import CollatzCutoff64
import CollatzFirstCrossing

/-! Keep the original R=ceil(q/128). The new certificate applies at the
odd predecessor and constructs an actual path in the proposed box. -/
namespace CollatzCrossingBox
open CollatzStrongInduction CollatzMersenneHeight CollatzCutoff64
open CollatzFirstCrossing CollatzBalancedDeadline CollatzExactDepth
open CollatzNormalizedCatalogue

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem small_parent (q P Y : ℕ) (p : 0<P) (odd : P%2=1) (step : 2*Y=3*P+1)
    (band : Y≤3*((q+127)/128)-4) :
    P≤2*((q+127)/128)-3 ∧ 64*P<q ∧ Route q (1024*Y) Y ∧
      (CollatzTriplingCertificate.Prior q → Good Y) := by
  have small : P≤2*((q+127)/128)-3 := by omega
  have cap : 64*P<q := by omega
  have rp := sharp_route q (1024*Y) P p (by omega) (by omega)
  have edge : shortcut P=Y := by rw [shortcut,if_neg (by omega)]; omega
  have ry := Route.forward rp (show shortcut P≤1024*Y by rw [edge]; omega)
  rw [edge] at ry
  exact ⟨small,cap,ry,fun prior => route_good _ _ _ prior ry⟩

theorem first_small (e q A C t x : ℕ) (fit : 10≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (pos : 0<x) (before : ¬Cross A C t x) (after : Cross A C (t+1) x)
    (prec : (q+127)/128≤landing t x) (small : landing (t+1) x≤4*((q+127)/128)) :
    let P := landing t x
    let Y := landing (t+1) x
    P≤2*((q+127)/128)-3 ∧ 64*P<q ∧ Route q (1024*Y) Y ∧
      (CollatzTriplingCertificate.Prior q → Good Y) := by
  intro P Y
  obtain ⟨odd,step,res,_,lo,hi,_⟩ := crossing_step A C t x pos before after
  have band := (cutoff_band e q Y P _ fit even qf prec step res lo hi).2.2 small
  have rf := cutoff_formula e q (by omega) even qf
  exact small_parent q P Y (CollatzLateBase.land_pos t pos) odd step (by omega)

theorem first_small_good (e q A C t x : ℕ) (fit : 10≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (pos : 0<x) (before : ¬Cross A C t x) (after : Cross A C (t+1) x)
    (prec : (q+127)/128≤landing t x) (small : landing (t+1) x≤4*((q+127)/128))
    (prior : CollatzTriplingCertificate.Prior q) : Good (landing t x) ∧ Good (landing (t+1) x) := by
  have gy := (first_small e q A C t x fit even qf pos before after prec small).2.2.2 prior
  have edge := (clocks t 1 x).1
  change landing (t+1) x=shortcut (landing t x) at edge
  exact ⟨(shortcut_good _).mpr (edge ▸ gy),gy⟩

/-- The first remaining dyadic band, with the end residues included. -/
theorem next_band (e q Y J : ℕ) (fit : 10≤e) (even : e%2=0) (qf : 3*q+1=2^e)
    (res : Y%3=2) (lo : 3*2^J<4*Y) (hi : Y<2^J) (above : 4*((q+127)/128)<Y) :
    e-6≤J ∧ (J=e-6 → 3*2^(e-8)+2≤Y ∧ Y≤6*((q+127)/128)-4) := by
  have rf := cutoff_formula e q (by omega) even qf
  constructor
  · by_contra! bad
    have cmp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show J≤e-7 by omega)
    omega
  · intro je
    rw [je] at lo hi
    have rep : 2^(e-6)=4*2^(e-8) := by rw [show e-6=2+(e-8) by omega,pow_add]; rfl
    have rep' : 2^(e-6)=2*2^(e-7) := by rw [show e-6=1+(e-7) by omega,pow_add]; rfl
    omega

theorem cap_mono {q b B x : ℕ} (h : Route q b x) (le : b≤B) : Route q B x := by
  induction h with
  | one size => exact Route.one (size.trans le)
  | forward _ size ih => exact Route.forward ih (size.trans le)
  | backward _ size ih => exact Route.backward ih (size.trans le)
  | triple _ before cls size ih => exact Route.triple ih before cls (size.trans le)

theorem route_cap {q B x : ℕ} (h : Route q B x) : x≤B := by cases h <;> assumption

theorem double_path (q B d u : ℕ) (src : Route q B u) (cap : 2^d*u≤B) : Route q B (2^d*u) := by
  induction d with
  | zero => simpa using src
  | succ d ih =>
    have rep : 2^(d+1)*u=2*(2^d*u) := by rw [pow_succ]; ring
    rw [rep] at cap ⊢
    have cur := ih (by omega)
    have eq : shortcut (2*(2^d*u))=2^d*u := by simp [shortcut]
    exact Route.backward (eq.symm ▸ cur) cap

theorem halve_path (q B d u : ℕ) (src : Route q B (2^d*u)) : Route q B u := by
  induction d with
  | zero => simpa using src
  | succ d ih =>
    have rep : 2^(d+1)*u=2*(2^d*u) := by rw [pow_succ]; ring
    rw [rep] at src
    have cap := route_cap src
    have eq : shortcut (2*(2^d*u))=2^d*u := by simp [shortcut]
    exact ih (eq ▸ Route.forward src (by rw [eq]; omega))

theorem odd_path (q B l u : ℕ) (pu : 0<u) (src : Route q B (2^l*u-1))
    (top : 3^l*u-1≤B) : Route q B (3^l*u-1) := by
  induction l generalizing u with
  | zero => simpa using src
  | succ l ih =>
    have pp : 0<2^l*u := by positivity
    have rep : 2^(l+1)*u=2*(2^l*u) := by rw [pow_succ]; ring
    have step : shortcut (2^(l+1)*u-1)=2^l*(3*u)-1 := by
      rw [rep,shortcut,if_neg (by omega),show 2^l*(3*u)=3*(2^l*u) by ring]; omega
    have dest : 3^(l+1)*u=3^l*(3*u) := by rw [pow_succ]; ring
    rw [dest] at top ⊢
    have le := Nat.mul_le_mul_right (3*u) (Nat.pow_le_pow_left (by decide : 2≤3) l)
    exact ih (3*u) (by omega) (step ▸ Route.forward src (by rw [step]; omega)) top

/-- General bounded visitor: route to the smaller core, then certify its
cofactor by ordinary edges before using the proper forward triple. -/
theorem run_visitor (q Y l d u b : ℕ) (_py : 0<Y) (pu : 0<u) (pl : 1≤l) (bd : d≤10)
    (tag : b%6=1) (proper : b<q) (eqb : 3*b+1=2^l*u) (eqy : 2^d*Y+1=3^l*u)
    (core : Route q (1024*Y) u) : Route q (1024*Y) Y := by
  let B := 1024*Y
  have top : 2^d*Y≤B := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bd)
  have le := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) l)
  have step : shortcut b=2^(l-1)*u := by
    rw [shortcut,if_neg (by omega),eqb,show 2^l*u=2*(2^(l-1)*u) by
      conv_lhs => rw [show l=(l-1)+1 by omega,pow_succ]
      ring]
    omega
  have ll := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show l-1≤l by omega))
  have up := double_path q B (l-1) u core (by omega)
  have rb : Route q B b := Route.backward (step.symm ▸ up) (by omega)
  have tr := Route.triple rb proper tag (by omega : 3*b≤B)
  rw [show 3*b=2^l*u-1 by omega] at tr
  have des := odd_path q B l u pu tr (by omega)
  rw [show 3^l*u-1=2^d*Y by omega] at des
  exact halve_path q B d Y des

/-- Every proper candidate of at least eight odd departures automatically
has a certified core at this height whenever its halving peak fits. -/
theorem long_visitor (q Y l d u b : ℕ) (py : 0<Y) (pu : 0<u) (pl : 8≤l) (bd : d≤10)
    (tag : b%6=1) (proper : b<q) (eqb : 3*b+1=2^l*u) (eqy : 2^d*Y+1=3^l*u) :
    Route q (1024*Y) Y := by
  have c := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) pl)
  have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) pl)
  have s := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bd)
  exact run_visitor q Y l d u b py pu (by omega) bd tag proper eqb eqy
    (sharp_route _ _ _ pu (by omega) (by omega))

/-- Two entire residue subfamilies of the next band have an in-box route. -/
theorem next_band_routes (q Y : ℕ) (large : 1024≤q) (py : 0<Y) (high : Y≤6*((q+127)/128)-4)
    (res : 4∣Y ∨ 27∣Y+1) : Route q (1024*Y) Y := by
  rcases res with ⟨u,eq⟩|⟨u,eq⟩
  · have cut : 64*u<q := by omega
    have ru := sharp_route q (1024*Y) u (by omega) (by omega) (by omega)
    have out : Route q (1024*Y) (4*u) := double_path q (1024*Y) 2 u ru (by omega)
    rwa [←eq] at out
  · have pu : 0<u := by omega
    have wpos : 0<8*u-1 := by omega
    have cut : 64*(8*u-1)<q := by omega
    have source := sharp_route q (1024*Y) (8*u-1) wpos (by omega) (by omega)
    have ry := odd_path q (1024*Y) 3 u pu source (by omega)
    change Route q (1024*Y) (27*u-1) at ry
    rwa [show 27*u-1=Y by omega] at ry

end CollatzCrossingBox
