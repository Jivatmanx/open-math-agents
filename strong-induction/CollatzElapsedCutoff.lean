import CollatzCrossingRuns

/-! A local positive deadline using only the parity residue at a checkpoint.
The first clock here is zero at the crossing itself. -/
namespace CollatzElapsedCutoff
open CollatzStrongInduction CollatzExactDepth CollatzRunVisitors CollatzPowers

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem cubic_step (x : ℕ) (large : 7≤x) :
    8*(shortcut x)^3≤2^(5*(x%2))*x^3 := by
  rcases Nat.mod_two_eq_zero_or_one x with ev|od
  · have step : 2*shortcut x=x := by rw [shortcut,if_pos ev]; omega
    have h := congrArg (fun z : ℕ => z^3) step
    change (2*shortcut x)^3=x^3 at h
    rw [mul_pow] at h
    rw [ev]; norm_num at h ⊢; omega
  · have step : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg (by omega)]; omega
    have cmp : 7*shortcut x≤11*x := by omega
    have h := Nat.pow_le_pow_left cmp 3
    rw [mul_pow,mul_pow] at h
    rw [od]; norm_num at h ⊢; omega

theorem cubic_growth (t x : ℕ) (away : ∀ i<t, 7≤landing i x) :
    2^(3*t)*(landing t x)^3≤2^(5*oddCount t x)*x^3 := by
  induction t generalizing x with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let y := shortcut x
    let p := oddCount t y
    have tail := ih y (fun i h => away (i+1) (by omega))
    have one := cubic_step x (away 0 (by omega))
    change 2^(3*t)*(landing t y)^3≤2^(5*p)*y^3 at tail
    change 8*y^3≤2^(5*(x%2))*x^3 at one
    change 2^(3*(t+1))*(landing t y)^3≤2^(5*(x%2+p))*x^3
    rw [show 3*(t+1)=3+3*t by ring,pow_add 2 3,
      show 5*(x%2+p)=5*p+5*(x%2) by ring,pow_add 2 (5*p)]
    calc
      _ = 8*(2^(3*t)*(landing t y)^3) := by ring
      _ ≤ 8*(2^(5*p)*y^3) := Nat.mul_le_mul_left _ tail
      _ = 2^(5*p)*(8*y^3) := by ring
      _ ≤ 2^(5*p)*(2^(5*(x%2))*x^3) := Nat.mul_le_mul_left _ one
      _ = _ := by ring

theorem parity_deadline (Y R m n : ℕ) (big : 7≤R) (height : Y<2^m*R)
    (bits : 5*oddCount n (Y%2^n)+3*m≤3*n) : ∃ i≤n, landing i Y<R := by
  let p := oddCount n Y
  have split := Nat.mod_add_div Y (2^n)
  have counted := count_cylinder n (Y%2^n) (Y/2^n)
  rw [split] at counted
  rw [←counted] at bits
  by_contra! miss
  have cg := cubic_growth n Y (fun i h => big.trans (miss i h.le))
  have final := Nat.pow_le_pow_left (miss n (le_refl _)) 3
  have upper := Nat.pow_lt_pow_left height (by decide : 3≠0)
  have high := Nat.mul_lt_mul_of_pos_left upper (by positivity : 0<2^(5*p))
  rw [mul_pow,←pow_mul,show m*3=3*m by ring] at high
  have exp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bits
  change 2^(5*p+3*m)≤2^(3*n) at exp
  rw [pow_add] at exp
  have a := Nat.mul_le_mul_right (R^3) exp
  have b := Nat.mul_le_mul_left (2^(3*n)) final
  change 2^(3*n)*(landing n Y)^3≤2^(5*p)*Y^3 at cg
  nlinarith only [a,b,high,cg]

/-- R = ceil(q/128). A single binary prefix gives a genuine target-clock
deadline for all crossing states that pass its odd-count test. -/
theorem elapsed_21 (Y q m : ℕ) (big : 7≤(q+127)/128)
    (height : Y<2^m*((q+127)/128))
    (bits : oddCount (21*m) (Y%2^(21*m))≤12*m) :
    ∃ i≤21*m, 128*landing i Y<q := by
  obtain ⟨i,le,ok⟩ := parity_deadline Y ((q+127)/128) m (21*m) big height (by omega)
  exact ⟨i,le,by omega⟩

private theorem root_laps (n : ℕ) : landing (2*n) 1=1 ∧ oddCount (2*n) 1=n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := clocks (2*n) 2 1
    rw [ih.1,ih.2,show landing 2 1=1 by decide,show oddCount 2 1=1 by decide] at h
    simpa only [show 2*(n+1)=2*n+2 by omega] using h

/-- The exact remaining local parity implication. A successful m gives a
deadline from the checkpoint. Eventual success for every crossing is open. -/
theorem remaining_parity {q Y : ℕ} (prior : CollatzTriplingCertificate.Prior q)
    (py : 0<Y) (big : 7≤(q+127)/128) :
    Good Y ↔ ∃ m, Y<2^m*((q+127)/128) ∧ oddCount (21*m) (Y%2^(21*m))≤12*m := by
  constructor
  · intro good
    obtain ⟨h,hit⟩ := CollatzBalancedDeadline.good_first good
    let m := h+2*(Y+1)
    have linear (i : ℕ) : i<2^i := by
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ]; omega
    have lo := Nat.mul_le_mul_left (2^m) (show 1≤(q+127)/128 by omega)
    have p := linear m
    refine ⟨m,by dsimp only [m] at p lo ⊢; omega,?_⟩
    let d := 10*m+Y+1
    have time : h+2*d=21*m := by dsimp only [d,m]; omega
    have lc := (clocks h (2*d) Y).2
    rw [time,hit.1,(root_laps d).2] at lc
    have ctr := count_cylinder (21*m) (Y%2^(21*m)) (Y/2^(21*m))
    rw [Nat.mod_add_div] at ctr
    have cap := odds_le h Y
    rw [←ctr,lc]; dsimp only [d,m]; omega
  · rintro ⟨m,sz,bits⟩
    obtain ⟨i,_,small⟩ := elapsed_21 Y q m big sz bits
    exact (landing_good i Y).mpr
      (CollatzTriplingCertificate.below_least prior (CollatzLateBase.land_pos i py) small)

end CollatzElapsedCutoff
