import CollatzTriplingDescent
import CollatzMersenneShadow

/-! The exact post-run obligation and the last-tripling obstruction. -/
namespace CollatzMersenneDecision
open CollatzStrongInduction CollatzTriplingCertificate CollatzTriplingDescent

set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem doubles (t r : ℕ) : Good (2^t*r) ↔ Good r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2^(t+1)*r=2*(2^t*r) by rw [pow_succ]; ring]
    exact (even_step _).trans ih

private theorem power_bit (h : ℕ) : ∃ k, Odd k ∧ 3^(2^(h+1))=1+2^(h+3)*k := by
  induction h with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨k,ok,eq⟩ := ih
    refine ⟨k+2^(h+2)*k^2,?_,?_⟩
    · obtain ⟨b,hb⟩ := ok
      exact ⟨b+2^(h+1)*k^2,by rw [pow_succ 2 (h+1)]; nlinarith only [hb]⟩
    · rw [pow_succ 2 (h+1),pow_mul 3 (2^(h+1)) 2,eq,
        show h+1+3=(h+3)+1 by omega,pow_succ 2 (h+3),pow_succ 2 (h+2)]
      ring

private theorem geometric (x u : ℕ) (xo : x%2=1) :
    ∃ a, a%2=u%2 ∧ x^u=1+(x-1)*a := by
  induction u with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ u ih =>
    obtain ⟨a,odd,eq⟩ := ih
    refine ⟨1+x*a,by rw [Nat.add_mod,Nat.mul_mod,xo,Nat.one_mul,odd]; omega,?_⟩
    rw [pow_succ,eq]
    have pos : 0<x := by omega
    have step : 1+(x-1)=x := by omega
    nlinarith only [step,congrArg (fun z : ℕ => (x-1)*a*z) step]

private theorem growth (e : ℕ) (big : 8≤e) : 4*e*2^e<3*3^e := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le big
  clear big
  induction a with
  | zero => decide
  | succ a ih =>
    let k := 8+a
    change 4*k*2^k<3*3^k at ih
    change 4*(k+1)*2^(k+1)<3*3^(k+1)
    have m := Nat.mul_le_mul_right (2^k) (show 8*(k+1)≤12*k by dsimp [k]; omega)
    rw [pow_succ,pow_succ]; nlinarith only [ih,m]

/-- The full initial odd block and every immediately following halving lead
to a specific odd integer strictly larger than q. -/
theorem forced_core (j : ℕ) (positive : 1≤j) :
    let e := 6*j+2
    ∃ h u R : ℕ, 3*j+1=2^h*u ∧ Odd u ∧ Odd R ∧ 3^e-1=2^(h+3)*R ∧
      Q j<R ∧ (Good (3*Q j) ↔ Good R) := by
  intro e
  obtain ⟨h,u,ou,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n:=3*j+1) (by omega)
  have ev : e=2^(h+1)*u := by dsimp [e]; rw [pow_succ]; nlinarith only [eq]
  obtain ⟨k,ok,source⟩ := power_bit h
  have ob := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=2^(h+1)))
  obtain ⟨a,ac,geom⟩ := geometric _ u ob
  have oa : Odd a := Nat.odd_iff.mpr (ac.trans (Nat.odd_iff.mp ou))
  let R := k*a
  have fr : 3^e=1+2^(h+3)*R := by
    rw [ev,pow_mul,geom,source,show 1+2^(h+3)*k-1=2^(h+3)*k by omega]; dsimp only [R]; ring
  have exactCore : 3^e-1=2^(h+3)*R := by omega
  have u1 : 1≤u := by have := Nat.odd_iff.mp ou; omega
  have size : 2^(h+3)≤4*e := by
    rw [ev,show h+3=(h+1)+2 by omega,pow_add 2 (h+1) 2]
    have := Nat.mul_le_mul_left (2^(h+1)) u1
    simp only [Nat.mul_one] at this; omega
  have qi := (family j).1
  change 3*Q j+1=2^e at qi
  have bigger : Q j<R := by
    by_contra! small
    have bound := Nat.mul_le_mul size small
    have gr := growth e (by dsimp [e]; omega)
    nlinarith only [bound,fr,gr,congrArg (fun v : ℕ => 4*e*v) qi,show 8≤e by dsimp [e]; omega]
  have fate := odd_run e 1 (by decide)
  simp only [Nat.mul_one] at fate
  rw [show 2^e-1=3*Q j by omega,exactCore] at fate
  exact ⟨h,u,R,eq,ou,ok.mul oa,exactCore,bigger,fate.trans (doubles _ _)⟩

theorem no_short_final_connection (H y a b : ℕ) (positive : 1≤H) :
    let j := 3^(H-1)
    y<3*Q j → a≤6*j+2 → b≤H → landing b y≠landing a (3*Q j) := by
  intro j small high low hit
  have exp : 6*j+2=2+2*3^H := by
    have power : 3^H=3^(H-1)*3 := by nth_rw 1 [show H=(H-1)+1 by omega]; rw [pow_succ]
    dsimp [j]; rw [power]; ring
  have familyEq := (family j).1
  change 3*Q j+1=2^(6*j+2) at familyEq
  rw [exp] at familyEq high
  have rep : 3*Q j=2^(2+2*3^H)-1 := by omega
  rw [rep] at small hit
  have strict := CollatzMersenneShadow.counterfamily H a b y small high hit
  have cap (t n : ℕ) : oddCount t n≤t := by
    induction t generalizing n with
    | zero => simp [oddCount]
    | succ t ih => rw [oddCount]; have := ih (shortcut n); omega
  have := cap b y
  omega

end CollatzMersenneDecision
