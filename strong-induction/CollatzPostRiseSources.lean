import CollatzPostRise

/-! Small ordinary sources and actual offered sources for e = 2 + 2*3^H.
The normalized native meeting estimate used in the accompanying note is
an external mathematical input. This file proves the deterministic bridges. -/
namespace CollatzPostRiseSources

open CollatzStrongInduction CollatzForcedTransfer CollatzTriplingCertificate CollatzPostRise

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-- Transport a numerical power comparison to every larger exponent. -/
private theorem grow (h k a b : ℕ) (base : 2^h*a≤3^h*b) (le : h≤k) :
    2^k*a≤3^k*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have both := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 2≤3) t)
  rw [pow_add,pow_add]
  nlinarith only [both]

/-- The cutoff itself certifies the Mersenne pair immediately preceding the target. -/
theorem preceding_pair (H : ℕ) (large : 11≤H) (prior : Prior (Q H)) :
    let e := E H
    let w := 2^(H+1)*U H-1
    0<w ∧ 128*w<Q H ∧ landing (H+1) w=2*mers (e-3) ∧
      Good (mers (e-3)) ∧ Good (mers (e-2)) := by
  intro e w
  obtain ⟨unit,um,_,qeq⟩ := unit_spec H (by omega)
  have up : 0<U H := by omega
  have p2 : 2≤2^(H+1) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤H+1 by omega)
  have prod : 2≤2^(H+1)*U H := by nlinarith only [Nat.mul_le_mul p2 (show 1≤U H by omega)]
  have wpos : 0<w := by dsimp only [w]; omega
  have bound := grow 11 H 64 1 (by decide) large
  have cut : 128*w<Q H := by
    dsimp only [w]; rw [pow_succ]
    have comp := Nat.mul_le_mul_right (U H) bound
    have pe : 0<2^H*2*U H := by positivity
    nlinarith only [comp,qeq,Nat.sub_le (2^H*2*U H) 1]
  have goodw := below_least prior wpos cut
  have big3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤H by omega)
  have eb : 4≤e := by dsimp only [e,E]; omega
  have split : 2^(e-2)=2*2^(e-3) := by
    conv_lhs => rw [show e-2=e-3+1 by omega,pow_succ]
    ring
  change 2^(e-2)=1+3^(H+1)*U H at unit
  rw [split] at unit
  have pp : 0<2^(e-3) := by positivity
  have run := (CollatzMersenneShadow.climb (H+1) (U H) up).1
  have endp : landing (H+1) w=2*mers (e-3) := by
    change landing (H+1) (2^(H+1)*U H-1)=2*(2^(e-3)-1)
    rw [run]; omega
  have small := (landing_good (H+1) w).mp goodw
  rw [endp] at small
  have gm := (even_step _).mp small
  have pair := adjacent_even (e-2) (by omega) (by dsimp only [e,E]; omega)
  rw [show e-2-1=e-3 by omega] at pair
  have common := (landing_good ((e-2)+1) (mers (e-3))).mp gm
  rw [pair.1,←pair.2] at common
  exact ⟨wpos,cut,endp,gm,(landing_good _ _).mpr common⟩

def V (H : ℕ) := (9^(3^H)-1)/8

private theorem halves3 (n : ℕ) : Good (8*n) ↔ Good n := by
  rw [show 8*n=2*(2*(2*n)) by ring]
  exact (even_step _).trans ((even_step _).trans (even_step _))

/-- The remaining adjacent normalized pair is V, 9V+1. -/
theorem normalized (H : ℕ) (large : 11≤H) (prior : Prior (Q H)) :
    Good (V H) ∧ (Good (mers (E H)) ↔ Good (9*V H+1)) := by
  have base := (preceding_pair H large prior).2.2.2.2
  have mod9 := (by decide : 9 ≡ 1 [MOD 8]).pow (3^H)
  change 9^(3^H)%8=1^(3^H)%8 at mod9
  rw [one_pow] at mod9
  change 9^(3^H)%8=1 at mod9
  have rep : 9^(3^H)=8*V H+1 := by
    let n := 9^(3^H)
    change n%8=1 at mod9
    have split := Nat.mod_add_div n 8
    rw [mod9] at split
    let b := n/8
    change 1+8*b=n at split
    change n=8*((n-1)/8)+1
    rw [←split]
    omega
  have iz : E H-2=2*3^H := by dsimp only [E]; omega
  have lo : 3^(E H-2)=8*V H+1 := by rw [iz,pow_mul]; exact rep
  have hi : 3^(E H)=9*(8*V H+1) := by dsimp only [E]; rw [pow_add,pow_mul]; rw [←rep]; rfl
  have small := (odd_run (E H-2) 1 (by decide)).mp (show Good (2^(E H-2)*1-1) by simpa [mers] using base)
  rw [Nat.mul_one,lo,show 8*V H+1-1=8*V H by omega] at small
  have upper := odd_run (E H) 1 (by decide)
  simp only [Nat.mul_one] at upper
  rw [hi,show 9*(8*V H+1)-1=8*(9*V H+1) by omega] at upper
  exact ⟨(halves3 _).mp small,upper.trans (halves3 _)⟩

private theorem reduce_power (x k T p : ℕ) (per : x^T ≡ 1 [MOD p]) :
    x^k ≡ x^(k%T) [MOD p] := by
  have m := Nat.ModEq.mul_left (x^(k%T)) (per.pow (k/T))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at m
  exact m

private theorem marker (H T h p r R : ℕ) (ix : H%T=h)
    (p3 : 3^T ≡ 1 [MOD p]) (base : 3^h%p=r) (p9 : 9^p ≡ 1 [MOD 8*p])
    (test : 9^r ≡ 1+8*R [MOD 8*p]) (sm : R<p) : V H%p=R := by
  have h3 := reduce_power 3 H T p p3
  change 3^H%p=3^(H%T)%p at h3
  rw [ix,base] at h3
  have h9 := reduce_power 9 (3^H) p (8*p) p9
  rw [h3] at h9
  have raw := h9.trans test
  let n := 9^(3^H)
  change n%(8*p)=(1+8*R)%(8*p) at raw
  rw [Nat.mod_eq_of_lt (show 1+8*R<8*p by omega)] at raw
  have split := Nat.mod_add_div n (8*p)
  rw [raw] at split
  have eq : n=1+8*(R+p*(n/(8*p))) := by nlinarith only [split]
  have v : V H=R+p*(n/(8*p)) := by
    change (n-1)/8=_
    conv_lhs => rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<8)]
  rw [v]; simp [Nat.add_mod,Nat.mod_eq_of_lt sm]

private theorem local_meeting (x t R : ℕ) (tag : x%2^t=R)
    (hit : landing t (9*R+1)=landing t R)
    (grade : 9*3^(oddCount t (9*R+1))=3^(oddCount t R)) :
    landing t (9*x+1)=landing t x := by
  let w := x/2^t
  have rep := Nat.mod_add_div x (2^t)
  rw [tag] at rep
  change R+2^t*w=x at rep
  have upper : 9*x+1=(9*R+1)+2^t*(9*w) := by rw [←rep]; ring
  calc
    _ = landing t (9*R+1)+3^(oddCount t (9*R+1))*(9*w) := by rw [upper,landing_cylinder]
    _ = landing t R+3^(oddCount t R)*w := by rw [hit,←grade]; ring
    _ = landing t x := by rw [←rep,landing_cylinder]

/-- Three short normalized meetings; the prior supplies both parities of H. -/
theorem short_classes (H : ℕ) (large : 11≤H) (prior : Prior (Q H))
    (cls : H%32=9 ∨ H%64=8 ∨ H%64=33) : Good (mers (E H)) := by
  obtain ⟨gv,g⟩ := normalized H large prior
  have close (t : ℕ) (hit : landing t (9*V H+1)=landing t (V H)) : Good (mers (E H)) := by
    apply g.mpr
    apply (landing_good t _).mpr
    rw [hit]; exact (landing_good t _).mp gv
  rcases cls with ix|ix|ix
  · have r := marker H 32 9 128 99 59 ix (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    exact close 7 (local_meeting _ 7 59 r (by decide) (by decide))
  · have r := marker H 64 8 256 161 33 ix (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    exact close 8 (local_meeting _ 8 33 r (by decide) (by decide))
  · have r := marker H 64 33 256 131 219 ix (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    exact close 8 (local_meeting _ 8 219 r (by decide) (by decide))

/-- Six exact traces of the negative shortcut map, written on magnitudes. -/
theorem six_seeds (d : ℕ) (lo : 78≤d) (hi : d≤83) :
    magnitudeEnd 569 (3^d+1)=1 ∧ magnitudeCount 569 (3^d+1)+d=359 := by
  interval_cases d <;> decide +kernel

/-- Every sufficiently deep H has an offered source whose actual forward path
meets M_(e-212), at clocks 569 and 359. -/
theorem offered_bridge (H : ℕ) (large : 138≤H) (prior : Prior (Q H)) :
    ∃ d : ℕ, 78≤d ∧ d≤83 ∧
      (H+1+d)%6=4 ∧ 2^(H+1+d)≤12*3^H ∧
      Good (3^(H+1+d)*U H-1) ∧
      landing 569 (3^(H+1+d)*U H-1)=landing 359 (mers (E H-212)) := by
  let d := 78+((9-H%6)%6)
  have dl : 78≤d := by dsimp only [d]; omega
  have dh : d≤83 := by dsimp only [d]; omega
  have cls : (H+1+d)%6=4 := by dsimp only [d]; omega
  have power := grow 138 H (2^84) 12 (by decide +kernel) large
  have cap : 2^(H+1+d)≤12*3^H := calc
    _ ≤ 2^(H+84) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^H*2^84 := pow_add _ _ _
    _ ≤ _ := by simpa only [Nat.mul_comm 12] using power
  have out := (offered H (H+1+d) (by omega) cls cap prior).2.2.2.2.2.2
  refine ⟨d,dl,dh,cls,cap,out,?_⟩
  obtain ⟨unit,modu,_,_⟩ := unit_spec H (by omega)
  have up : 0<U H := by omega
  obtain ⟨seed,count⟩ := six_seeds d dl dh
  let B := 2^(E H-571)
  have pos : 0<B := by dsimp only [B]; positivity
  have lo := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 6≤H by omega)
  have big : 571≤E H := by dsimp only [E]; omega
  have split : 2^569*B=2^(E H-2) := by
    dsimp only [B]; rw [←pow_add,show 569+(E H-571)=E H-2 by omega]
  have adc : (3^(H+1+d)*U H-1)+(3^d+1)=2^569*(3^d*B) := by
    rw [pow_add 3 (H+1) d,show (3^(H+1)*3^d)*U H=3^d*(3^(H+1)*U H) by ring,
      show 2^569*(3^d*B)=3^d*(2^569*B) by ring,split,unit]
    have positive : 0<3^d*(3^(H+1)*U H) := by positivity
    rw [Nat.mul_add]; omega
  have first := (complementary _ _ _ _ adc).1
  rw [seed,←Nat.mul_assoc,←pow_add,count] at first
  have mform : mers (E H-212)=2^359*B-1 := by
    dsimp only [mers,B]; rw [←pow_add,show 359+(E H-571)=E H-212 by omega]
  rw [mform,(CollatzMersenneShadow.climb 359 B pos).1]
  omega

private theorem path_bounds (t x : ℕ) :
    x+1≤2^t*(landing t x+1) ∧ 2^t*(landing t x+1)≤3^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [landing]
  | succ t ih =>
    obtain ⟨l,r⟩ := ih (shortcut x)
    have one : x+1≤2*(shortcut x+1) ∧ 2*(shortcut x+1)≤3*(x+1) := by
      simp only [shortcut]; split_ifs <;> omega
    simp only [landing,pow_succ]
    constructor
    · nlinarith only [one.1,Nat.mul_le_mul_left 2 l]
    · nlinarith only [Nat.mul_le_mul_left 2 r,Nat.mul_le_mul_left (3^t) one.2]

/-- At a post-rise meeting, every offered state must pay for the original
rise if only a short prefix is allowed on the higher arm. -/
theorem visitor_clocks (H l a b : ℕ) (pos : 0<H)
    (hit : landing a (3^(E H)-1)=landing b (3^l*U H-1)) :
    (2^b*3^(E H))*3^(H+1)<(2^a*3^(b+l))*2^(E H-2) := by
  obtain ⟨unit,modu,_,_⟩ := unit_spec H pos
  have up : 0<U H := by omega
  have h := (path_bounds a (3^(E H)-1)).1
  have v := (path_bounds b (3^l*U H-1)).2
  have phi : 0<3^(E H) := by positivity
  have plo : 0<3^l*U H := by positivity
  rw [hit,Nat.sub_add_cancel phi] at h
  rw [Nat.sub_add_cancel plo] at v
  have comp : 2^b*3^(E H)≤(2^a*3^(b+l))*U H := by
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_left (2^b) h,Nat.mul_le_mul_left (2^a) v]
  calc
    _ ≤ ((2^a*3^(b+l))*U H)*3^(H+1) := Nat.mul_le_mul_right _ comp
    _ = (2^a*3^(b+l))*(3^(H+1)*U H) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

end CollatzPostRiseSources
