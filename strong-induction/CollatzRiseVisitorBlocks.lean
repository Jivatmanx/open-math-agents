import CollatzMersenneClose
import CollatzCompanionBarrier

/-! Ordinary arms, the original strict license and the necessary residue for
visiting the first rises. The large finite exclusions are verified separately. -/
namespace CollatzRiseVisitorBlocks
open CollatzStrongInduction CollatzExactDepth CollatzRunVisitors CollatzCrest
open CollatzPostRise CollatzTriplingCertificate CollatzMersenneShadow
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem surplus (H a t b : ℕ) (big : 3≤H) (tag : Eligible b) (proper : b<Q H)
    (hit : (a≤E H ∧ landing t (3*b)=landing a (mers (E H))) ∨
      (a≤E H-1 ∧ landing t (3*b)=landing a (mers (E H-1)))) : a+H+1≤oddCount t (3*b) := by
  rcases hit with ⟨fit,eq⟩|⟨fit,eq⟩
  · have form := (CollatzCrestCompanion.family_data H big).2.2.2.1
    change 3*Q H+1=2^(E H)*1 at form
    have lower : 3*b<mers (E H) := by dsimp [mers];omega
    exact CollatzMersenneShadow.counterfamily H a t (3*b) lower fit eq
  · by_contra! bad
    have fee := (CollatzCompanionBarrier.mersenne_half H b a t big tag fit eq (by omega)).1
    dsimp [CollatzCrestCompanion.companion] at fee
    omega

theorem two (b l d u y : ℕ) (tag : Eligible b) (lp : 0<l) (up : 0<u)
    (form : 3*b+1=2^l*u) (endp : 3^l*u=2^d*y+1) :
    landing l b=u ∧ landing (l+d) (3*b)=y ∧ oddCount (l+d) (3*b)=l := by
  have start := climb l u up
  rw [show 2^l*u-1=3*b by omega,endp,Nat.add_sub_cancel] at start
  obtain ⟨endv,od⟩ := CollatzRunVisitors.halves d y
  obtain ⟨v,p⟩ := clocks l d (3*b)
  rw [start.1,endv] at v
  rw [start.1,start.2,od,Nat.add_zero] at p
  exact ⟨lower_clock b l u tag lp form,v,p⟩

/-- The lower arm is rooted by the existing cutoff before tripling b. -/
theorem licensed_two (q b l d u y : ℕ) (prior : Prior q) (tag : Eligible b) (proper : b<q)
    (large : 9≤l) (up : 0<u) (form : 3*b+1=2^l*u) (endp : 3^l*u=2^d*y+1) :
    128*u<q ∧ Good b ∧ Good (3*b) ∧ Good y := by
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  have mul := Nat.mul_le_mul_right u p
  norm_num at mul
  have cut : 128*u<q := by omega
  obtain ⟨low,hit,_⟩ := two b l d u y tag (by omega) up form endp
  have gu := below_least prior up cut
  have gb := (landing_good l b).mpr (low.symm ▸ gu)
  have high := prior b proper tag gb
  exact ⟨cut,gb,high,hit ▸ (landing_good _ _).mp high⟩

theorem four (b s l d v u y : ℕ) (tag : Eligible b) (sp : 0<s) (vp : 0<v) (up : 0<u)
    (start : 3*b+1=2^s*v) (middle : 3^s*v+1=2^(l+1)*u) (endp : 3^l*u=2^d*y+1) :
    landing s b=v ∧ landing (s+1+l+d) (3*b)=y ∧ oddCount (s+1+l+d) (3*b)=s+l := by
  let z := 2^l*u-1
  have ppos : 0<2^l*u := by positivity
  have even : 3^s*v-1=2*z := by
    rw [show 2^(l+1)*u=2*(2^l*u) by rw [pow_succ];ring] at middle
    dsimp [z];omega
  have rise := climb s v vp
  rw [show 2^s*v-1=3*b by omega,even] at rise
  have h := clocks s 1 (3*b)
  rw [rise.1,rise.2,show landing 1 (2*z)=z by change shortcut (2*z)=z;simp [shortcut],
    show oddCount 1 (2*z)=0 by change (2*z)%2+0=0;omega,Nat.add_zero] at h
  have next := climb l u up
  change landing l z=3^l*u-1 ∧ oddCount l z=l at next
  rw [endp,Nat.add_sub_cancel] at next
  have hi := clocks (s+1) l (3*b)
  rw [h.1,h.2,next.1,next.2] at hi
  have fin := clocks (s+1+l) d (3*b)
  rw [hi.1,hi.2,(CollatzRunVisitors.halves d y).1,(CollatzRunVisitors.halves d y).2,Nat.add_zero] at fin
  exact ⟨lower_clock b s v tag sp start,fin⟩

theorem four_equation (s l d v u y : ℕ) (mid : 3^s*v+1=2^(l+1)*u)
    (last : 3^l*u=2^d*y+1) : 2^(l+1)*(2^d*y+1)=3^(s+l)*v+3^l := by
  rw [←last,pow_add 3]
  nlinarith only [congrArg (fun n : ℕ => 3^l*n) mid]

/-- Additive natural-number form of (2^a-2^i 3^a)2^d = 2^a modulo 3^(a+J). -/
theorem two_residue (H i a d l u y : ℕ) (hp : 0<H) (fit : a≤E H-2+i)
    (value : y+1=3^a*2^(E H-2+i-a)) (endp : 3^l*u=2^d*y+1)
    (excess : a+(H+1)≤l) :
    2^a*2^d ≡ 2^i*3^a*2^d+2^a [MOD 3^(a+(H+1))] := by
  have split : 2^a*2^(E H-2+i-a)=2^(E H-2)*2^i := by
    rw [←pow_add,show a+(E H-2+i-a)=E H-2+i by omega,pow_add]
  have uf := (unit_spec H hp).1
  have val : 2^a*(y+1)=3^a*((1+3^(H+1)*U H)*2^i) := by
    rw [value,←uf,←split];ring
  let m := 3^(a+(H+1))
  have master : 2^a*2^d + 2^a*(3^l*u) = (2^i*3^a*2^d+2^a)+m*(U H*2^i*2^d) := by
    rw [endp];dsimp only [m];rw [pow_add 3]
    nlinarith only [congrArg (fun n : ℕ => n*2^d) val]
  have div : m∣2^a*(3^l*u) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 excess) u) _
  have eq := congrArg (fun n : ℕ => n%m) master
  have left : (2^a*2^d + 2^a*(3^l*u))%m=(2^a*2^d)%m := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]
  let x := 2^i*3^a*2^d+2^a
  let z := U H*2^i*2^d
  have right : (x+m*z)%m=x%m := by
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  exact left.symm.trans (eq.trans right)

#print axioms surplus
#print axioms licensed_two
#print axioms four
#print axioms four_equation
#print axioms two_residue
end CollatzRiseVisitorBlocks
