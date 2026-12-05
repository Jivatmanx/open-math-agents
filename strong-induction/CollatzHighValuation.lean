import CollatzNumericalDescent

/-! A numerically least directed failure has 2-adic valuation below 18. -/
namespace CollatzHighValuation
open CollatzStrongInduction CollatzLatePowers CollatzNumericalDescent

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem rows (t : ℕ) :
    (landing 5 (32*t+2)=9*t+1 ∧ landing 5 (9*(32*t+2)+2)=27*t+2) ∧
    (landing 6 (64*t+2)=27*t+2 ∧ landing 6 (9*(64*t+2)+2)=27*t+1) := by
  have a := landing_cylinder 5 2 t
  have b := landing_cylinder 5 20 (9*t)
  have c := landing_cylinder 6 2 t
  have d := landing_cylinder 6 20 (9*t)
  change landing 5 (2+32*t)=1+9*t at a
  change landing 5 (20+32*(9*t))=2+3*(9*t) at b
  change landing 6 (2+64*t)=2+27*t at c
  change landing 6 (20+64*(9*t))=1+3*(9*t) at d
  exact ⟨⟨by rw [show 32*t+2=2+32*t by ring,a]; ring,
    by rw [show 9*(32*t+2)+2=20+32*(9*t) by ring,b]; ring⟩,
    ⟨by rw [show 64*t+2=2+64*t by ring,c]; ring,
    by rw [show 9*(64*t+2)+2=20+64*(9*t) by ring,d]; ring⟩⟩

theorem bridge_five {z t : ℕ} (prior : Prior z) (eligible : 3∣t) (small : 32*t+2<z)
    (known : Good (9*t+1)) : Good (27*t+2) := by
  obtain ⟨lo,hi⟩ := (rows t).1
  have gu := (landing_good 5 _).mpr (Eq.mpr (congrArg Good lo) known)
  have gp := prior _ small (by omega) gu
  exact Eq.mp (congrArg Good hi) ((landing_good 5 _).mp gp)

theorem bridge_six {z t : ℕ} (prior : Prior z) (eligible : 3∣t) (small : 64*t+2<z)
    (known : Good (27*t+2)) : Good (27*t+1) := by
  obtain ⟨lo,hi⟩ := (rows t).2
  have gu := (landing_good 6 _).mpr (Eq.mpr (congrArg Good lo) known)
  have gp := prior _ small (by omega) gu
  exact Eq.mp (congrArg Good hi) ((landing_good 6 _).mp gp)

private theorem two_cycle (r : ℕ) :
    landing (2*r) 2=2 ∧ oddCount (2*r) 2=r ∧
    landing (2*r+1) 2=1 ∧ oddCount (2*r+1) 2=r := by
  induction r with
  | zero => decide
  | succ r ih =>
    obtain ⟨a,p⟩ := CollatzExactDepth.clocks (2*r) 2 2
    obtain ⟨b,q⟩ := CollatzExactDepth.clocks (2*r+1) 2 2
    rw [ih.1] at a p
    rw [ih.2.2.1] at b q
    change landing (2*r+2) 2=2 at a
    change oddCount (2*r+2) 2=oddCount (2*r) 2+1 at p
    change landing (2*r+1+2) 2=1 at b
    change oddCount (2*r+1+2) 2=oddCount (2*r+1) 2+1 at q
    rw [show 2*(r+1)=2*r+2 by omega,show 2*r+2+1=2*r+1+2 by omega]
    exact ⟨a,by omega,b,by omega⟩

private theorem root_count (a : ℕ) : oddCount a 2=a/2 := by
  rcases (show a=2*(a/2) ∨ a=2*(a/2)+1 by omega) with e|e
  · nth_rw 1 [e]; exact (two_cycle _).2.1
  · nth_rw 1 [e]; exact (two_cycle _).2.2.2

private theorem step_down_two (a : ℕ) (ha : 2≤a) : landing (a-2) 2=landing a 2 := by
  have e := (CollatzExactDepth.clocks 2 (a-2) 2).1
  rw [show 2+(a-2)=a by omega] at e; exact e.symm

theorem endpoint (a v : ℕ) :
    landing a (9*(2^a*v)+2)=3^(a/2+2)*v+landing a 2 := by
  rw [show 9*(2^a*v)+2=2+2^a*(9*v) by ring,landing_cylinder,root_count,pow_add]
  ring

theorem pair_endpoints (a v : ℕ) (ha : 2≤a) :
    let z := 2^a*v
    landing (a-2) (9*(z/4)+2)=3^(a/2+1)*v+landing a 2 ∧
    landing a (9*z+2)=3^(a/2+2)*v+landing a 2 := by
  have rep : 2^a*v=4*(2^(a-2)*v) := by
    conv_lhs => rw [show a=2+(a-2) by omega,pow_add]
    ring
  have quarter : 2^a*v/4=2^(a-2)*v := by rw [rep]; omega
  exact ⟨by rw [quarter,endpoint,step_down_two _ ha,show (a-2)/2+2=a/2+1 by omega],
    endpoint _ _⟩

private theorem budgets (n v : ℕ) (pos : 0<v) :
    96*3^(7+n)*v+2<2^(18+2*n)*v ∧ 64*3^(8+n)*v+2<2^(19+2*n)*v := by
  induction n with
  | zero => norm_num1; omega
  | succ n ih =>
    obtain ⟨e,o⟩ := ih
    rw [show 7+(n+1)=(7+n)+1 by omega,pow_succ 3 (7+n),
      show 8+(n+1)=(8+n)+1 by omega,pow_succ 3 (8+n),
      show 18+2*(n+1)=(18+2*n)+2 by omega,pow_add 2 (18+2*n) 2,
      show 19+2*(n+1)=(19+2*n)+2 by omega,pow_add 2 (19+2*n) 2]
    constructor
    · nlinarith only [e,Nat.zero_le (2^(18+2*n)*v)]
    · nlinarith only [o,Nat.zero_le (2^(19+2*n)*v)]

theorem high_valuation (a v : ℕ) (ha : 18≤a) (pos : 0<v) (eligible : (2^a*v)%3=2)
    (known : Good (2^a*v)) (prior : Prior (2^a*v)) : Good (9*(2^a*v)+2) := by
  let z := 2^a*v
  let q := z/4
  let r := a/2
  have ez : z=4*q := by
    dsimp only [z,q]
    have rep : 2^a*v=4*(2^(a-2)*v) := by
      conv_lhs => rw [show a=2+(a-2) by omega,pow_add]
      ring
    omega
  change z%3=2 at eligible
  change Good z at known
  have zp : 0<z := by dsimp [z]; positivity
  have eq : q%3=2 := by omega
  have gq : Good q := ((even_step q).mp ((even_step (2*q)).mp (by
    have e : z=2*(2*q) := by omega
    exact e ▸ known)))
  have gp := prior q (by change q<z; omega) eq gq
  obtain ⟨low,hi⟩ := pair_endpoints a v (by omega)
  change landing (a-2) (9*q+2)=3^(r+1)*v+landing a 2 at low
  have start := Eq.mp (congrArg Good low) ((landing_good (a-2) _).mp gp)
  apply (landing_good a _).mpr
  rw [hi]
  change Good (3^(r+2)*v+landing a 2)
  let n := r-9
  have rn : r=9+n := by dsimp [n,r]; omega
  obtain ⟨evenBudget,oddBudget⟩ := budgets n v pos
  rcases (show a=2*r ∨ a=2*r+1 by dsimp [r]; omega) with even|odd
  · have ap : a=18+2*n := by omega
    have eps : landing a 2=2 := even ▸ (two_cycle r).1
    rw [eps] at start ⊢
    let t := 3^(7+n)*v
    have small : 32*(3*t)+2<z := by dsimp only [z,t]; rw [ap]; nlinarith only [evenBudget]
    have div : 3∣t := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have sl : 3^(r+1)*v=27*t := by dsimp only [t]; rw [show r+1=3+(7+n) by omega,pow_add]; ring
    have en : 3^(r+2)*v=27*(3*t) := by dsimp only [t]; rw [show r+2=4+(7+n) by omega,pow_add]; ring
    rw [sl] at start
    have mid := bridge_six prior div (by change 64*t+2<z; omega) start
    have out := bridge_five (t:=3*t) prior (dvd_mul_right _ _) small (by
      rw [show 9*(3*t)=27*t by ring]; exact mid)
    rw [en]; exact out
  · have ap : a=19+2*n := by omega
    have eps : landing a 2=1 := odd ▸ (two_cycle r).2.2.1
    rw [eps] at start ⊢
    let t := 3^(8+n)*v
    have small : 64*t+2<z := by dsimp only [z,t]; rw [ap]; nlinarith only [oddBudget]
    have div : 3∣t := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have sl : 3^(r+1)*v=9*t := by dsimp only [t]; rw [show r+1=2+(8+n) by omega,pow_add]; ring
    have en : 3^(r+2)*v=27*t := by dsimp only [t]; rw [show r+2=3+(8+n) by omega,pow_add]; ring
    rw [sl] at start; rw [en]
    exact bridge_six prior div small (bridge_five prior div (by change 32*t+2<z; omega) start)

theorem divisible_18 (z : ℕ) (div : 2^18∣z) (eligible : z%3=2) (known : Good z)
    (prior : Prior z) : Good (9*z+2) := by
  obtain ⟨v,ev⟩ := div
  have pos : 0<v := by
    by_contra! h
    have zero : v=0 := by omega
    rw [zero,mul_zero] at ev
    rw [ev] at eligible
    contradiction
  rw [ev] at eligible known prior ⊢
  exact high_valuation 18 v (by decide) pos eligible known prior

private def smallClocks (i : ℕ) := ([6,16,75,23,71,35,64,66,49] : List ℕ).getD i 0

private theorem small_hits (i : Fin 9) :
    landing (smallClocks i.val) (9*2^(2*i.val+1)+2)=1 := by fin_cases i <;> decide +kernel

theorem pure_power (k : ℕ) (pos : 1≤k) (prior : Prior (2^(2*k-1))) : Good (9*2^(2*k-1)+2) := by
  by_cases big : 10≤k
  · have hr : 2*k-1=2*(k-1)+1 := by omega
    have res : (2^(2*k-1)*1)%3=2 := by
      have md := (((by decide : 2^2 ≡ 1 [MOD 3]).pow (k-1)).mul_right 2)
      rw [←pow_mul,←pow_succ,←hr,one_pow,one_mul] at md
      change 2^(2*k-1)%3=2 at md; simpa only [mul_one] using md
    have first : FirstHit 1 0 := ⟨rfl,by omega⟩
    have lo := (CollatzMinusOneWindow.halving_rank (2*k-1) 1 0 (by decide) first).1
    have known := (landing_good (2*k-1+0) (2^(2*k-1)*1)).mpr (lo.symm ▸ good_one)
    simpa only [mul_one] using high_valuation (2*k-1) 1 (by omega) (by decide) res known
      (by simpa only [mul_one] using prior)
  · let i : Fin 9 := ⟨k-1,by omega⟩
    have h := small_hits i
    rw [show 2*i.val+1=2*k-1 by dsimp [i]; omega] at h
    exact (landing_good (smallClocks i.val) _).mpr (h.symm ▸ good_one)

end CollatzHighValuation
