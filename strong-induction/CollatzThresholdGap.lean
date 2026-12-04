import CollatzLatePowers

/-!
# Separation from the powers-of-three passing threshold

A permanent failure has a linearly growing deficit. A near miss at an
arbitrary time gives a later witness; an independently verified horizon
for the finite base gives an explicit recovery window. This does not prove
that every exceptional orbit enters the near-miss band.
-/
namespace CollatzThresholdGap
open CollatzStrongInduction CollatzLatePowers

private theorem add_time (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]
    simp only [landing,oddCount,h,c,Nat.add_assoc]
    constructor <;> trivial

private theorem laps (m : ℕ) :
    landing (2*m) 1=1 ∧ oddCount (2*m) 1=m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := add_time (2*m) 2 1
    rw [ih.1,ih.2] at h
    have w : landing 2 1=1 ∧ oddCount 2 1=1 := by decide
    rw [w.1,w.2] at h
    simpa only [show 2*(m+1)=2*m+2 by omega] using h

set_option exponentiation.threshold 8192 in
/-- This calibration, and the determinant identity 485*3113-306*4934=1,
are the only numerical refinements of the previous score. -/
private theorem calibration : (3*(2^17)+1)^3113 ≤ 2^4934*(2^17)^3113 := by decide

private theorem step_bound {B p q n : ℕ} (pos : 0<B) (hn : B≤n)
    (cal : (3*B+1)^q≤2^p*B^q) :
    2^q*(shortcut n)^q≤2^(p*(n%2))*n^q := by
  by_cases even : n%2=0
  · rw [←mul_pow,shortcut,if_pos even,show 2*(n/2)=n by omega,even]
    simp
  · have odd : n%2=1 := by omega
    rw [←mul_pow,shortcut,if_neg even,show 2*((3*n+1)/2)=3*n+1 by omega,odd,Nat.mul_one]
    have small : (3*n+1)*B≤(3*B+1)*n := by nlinarith only [hn]
    have scaled : (3*n+1)^q*B^q≤(2^p*n^q)*B^q := calc
      _ ≤ (3*B+1)^q*n^q := by simpa only [mul_pow] using Nat.pow_le_pow_left small q
      _ ≤ (2^p*B^q)*n^q := Nat.mul_le_mul_right _ cal
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)

theorem entry_by_clock {B p q : ℕ} (pos : 0<B) (qp : 0<q)
    (cal : (3*B+1)^q≤2^p*B^q) (t x : ℕ)
    (score : 2^(p*oddCount t x)*x^q≤2^(q*t)*B^q) :
    ∃ s≤t, landing s x≤B := by
  induction t generalizing x with
  | zero =>
    simp only [oddCount,Nat.mul_zero,pow_zero,Nat.one_mul] at score
    exact ⟨0,le_refl _,(Nat.pow_le_pow_iff_left (by omega : q≠0)).mp score⟩
  | succ t ih =>
    by_cases small : x≤B
    · exact ⟨0,by omega,small⟩
    have localBound := step_bound pos (le_of_lt (lt_of_not_ge small)) cal
    have scaled : 2^q*(2^(p*oddCount t (shortcut x))*(shortcut x)^q) ≤
        2^q*(2^(q*t)*B^q) := calc
      _ = 2^(p*oddCount t (shortcut x))*(2^q*(shortcut x)^q) := by ring
      _ ≤ 2^(p*oddCount t (shortcut x))*(2^(p*(x%2))*x^q) :=
        Nat.mul_le_mul_left _ localBound
      _ = 2^(p*oddCount (t+1) x)*x^q := by rw [oddCount,Nat.mul_add,pow_add]; ring
      _ ≤ _ := score
      _ = _ := by rw [Nat.mul_succ,pow_add 2 (q*t) q]; ring
    obtain ⟨s,hs,hit⟩ := ih (shortcut x) (Nat.le_of_mul_le_mul_left scaled (by positivity))
    exact ⟨s+1,by omega,hit⟩

/-- A signed deficit at most (t+17)/4934, written without division or
subtraction. This contains the original passing region. -/
def Near (k t : ℕ) : Prop := 4934*(k+oddCount t (3^k))≤3113*(t+17)

theorem near_iff (k t : ℕ) : Near k t ↔
    4934*(485*(k+oddCount t (3^k)))≤4934*(306*(t+17))+(t+17) := by
  unfold Near
  omega

set_option exponentiation.threshold 8192 in
theorem near_entry {k t : ℕ} (h : Near k t) :
    ∃ s≤t, landing s (3^k)≤2^17 := by
  apply entry_by_clock (by decide : 0<2^17) (by decide : 0<3113) calibration
  have start := Nat.pow_le_pow_left (by decide : 3^3113≤2^4934) k
  rw [←pow_mul 3 3113 k,Nat.mul_comm 3113 k,pow_mul 3 k 3113] at start
  calc
    _ ≤ 2^(4934*oddCount t (3^k))*(2^4934)^k := Nat.mul_le_mul_left _ start
    _ = 2^(4934*(k+oddCount t (3^k))) := by
      rw [←pow_mul 2 4934 k,Nat.mul_add,pow_add 2 (4934*k) (4934*oddCount t (3^k))]
      exact Nat.mul_comm _ _
    _ ≤ 2^(3113*(t+17)) := Nat.pow_le_pow_right (by decide) h
    _ = _ := by rw [Nat.mul_add,pow_add 2 (3113*t) (3113*17),←pow_mul 2 17 3113]

theorem near_converges {k t : ℕ} (h : Near k t) : Good (3^k) := by
  obtain ⟨s,_,hs⟩ := near_entry h
  exact (landing_good s _).mpr
    (CollatzLateBase.verified _ (CollatzLateBase.land_pos s (by positivity)) hs)

theorem failure_gap {k : ℕ} (failure : ¬∃ u, Pass k u) (t : ℕ) :
    4934*(306*(t+17))+(t+17)<4934*(485*(k+oddCount t (3^k))) := by
  by_contra! close
  exact failure ((power_score_iff k).mp (near_converges ((near_iff k t).mpr close)))

def BaseHorizon (L : ℕ) : Prop :=
  1≤L ∧ ∀ n, 0<n → n≤2^17 → ∃ a≤L, landing a n=1

private theorem root_wait (b : ℕ) : ∃ d≤1, landing (b+d) 1=1 := by
  let d := b%2
  have e : b+d=2*((b+d)/2) := by dsimp [d]; omega
  exact ⟨d,by dsimp [d]; omega,e ▸ (laps ((b+d)/2)).1⟩

theorem base_horizon_exists : ∃ L, BaseHorizon L := by
  classical
  have hit (i : Fin (2^17)) : ∃ a, landing a (i.val+1)=1 := by
    have g := CollatzLateBase.verified (i.val+1) (by omega) (by omega)
    obtain ⟨a,b,meet⟩ := (eventual_meeting_iff good_one).mp g
    obtain ⟨d,_,hd⟩ := root_wait b
    have l := (add_time a d (i.val+1)).1
    rw [meet,←(add_time b d 1).1,hd] at l
    exact ⟨a+d,l⟩
  let f (i : Fin (2^17)) := Classical.choose (hit i)
  refine ⟨1+∑ i : Fin (2^17), f i,⟨by omega,?_⟩⟩
  intro n positive upper
  let i : Fin (2^17) := ⟨n-1,by omega⟩
  have h := Classical.choose_spec (hit i)
  change landing (f i) (i.val+1)=1 at h
  rw [show i.val+1=n by dsimp [i]; omega] at h
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=f)
    (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
  exact ⟨f i,by omega,h⟩

private theorem near_to_root {L k t : ℕ} (base : BaseHorizon L) (h : Near k t) :
    ∃ r≤L, landing r (landing t (3^k))=1 := by
  obtain ⟨s,hs,small⟩ := near_entry h
  obtain ⟨a,ha,root⟩ := base.2 _ (CollatzLateBase.land_pos _ (by positivity)) small
  have first := (add_time s a (3^k)).1.trans root
  by_cases future : t≤s+a
  · refine ⟨s+a-t,by omega,?_⟩
    rw [←(add_time t (s+a-t) _).1,show t+(s+a-t)=s+a by omega,first]
  · let b := t-(s+a)
    obtain ⟨d,hd,atRoot⟩ := root_wait b
    refine ⟨d,hd.trans base.1,?_⟩
    have old := (add_time (s+a) b (3^k)).1
    rw [show s+a+b=t by dsimp [b]; omega,first] at old
    rw [old,←(add_time b d 1).1,atRoot]

private theorem odd_le (a n : ℕ) : oddCount a n≤a := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih => rw [oddCount]; have := ih (shortcut n); omega

/-- Quantitative future crossing after a near miss at an arbitrary time.
The base horizon exists independently of k and t. -/
theorem near_recovery {L k t d : ℕ} (base : BaseHorizon L) (close : Near k t)
    (shortfall : 485*(k+oddCount t (3^k))≤306*(t+17)+d) :
    ∃ u, t≤u ∧ u≤t+L+2*((d+179*L+126)/127) ∧ Pass k u := by
  obtain ⟨r,hr,root⟩ := near_to_root base close
  let m := (d+179*L+126)/127
  have enough : d+179*L≤127*m := by dsimp [m]; omega
  have c := add_time t r (3^k)
  have q := (add_time (t+r) (2*m) (3^k)).2
  rw [c.1,root,(laps m).2,c.2] at q
  have bound := odd_le r (landing t (3^k))
  refine ⟨t+r+2*m,by omega,by dsimp [m]; omega,?_⟩
  unfold Pass
  omega

/-- For every exponent and every clock, a sub-threshold observation in the
widening band recovers within a constant plus 2*d/127 additional steps.
The constant is independent of k, t and the earlier witness clocks. -/
theorem uniform_recovery : ∃ C : ℕ, ∀ k t d : ℕ,
    485*(k+oddCount t (3^k))≤306*(t+17)+d → 4934*d≤t+17 →
    ∃ u, t≤u ∧ 127*(u-t)≤C+2*d ∧ Pass k u := by
  obtain ⟨L,base⟩ := base_horizon_exists
  refine ⟨485*L+252,?_⟩
  intro k t d shortfall width
  have close : Near k t := (near_iff k t).mpr (by omega)
  obtain ⟨u,after,bound,pass⟩ := near_recovery base close shortfall
  exact ⟨u,after,by omega,pass⟩

private theorem root_segment_gain {r n : ℕ} (rn : landing r n=1) (two : 2≤n)
    (short : r≤612) : 485*oddCount r n≤306*r := by
  let w := oddCount r n
  have eq := CollatzPowers.affine r n
  rw [rn,Nat.mul_one] at eq
  have h : 2*3^w≤2^r := calc
    _ = 3^w*2 := Nat.mul_comm _ _
    _ ≤ 3^w*n := Nat.mul_le_mul_left _ two
    _ ≤ _ := by dsimp only [w]; omega
  have e : 2^(12+19*w)≤2^(12*r) := calc
    _ = 2^12*(2^19)^w := by rw [pow_add 2 12 (19*w),pow_mul 2 19 w]
    _ ≤ 2^12*(3^12)^w := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2^19≤3^12) w)
    _ = (2*3^w)^12 := by rw [mul_pow,←pow_mul 3 12 w,←pow_mul 3 w 12,Nat.mul_comm 12 w]
    _ ≤ (2^r)^12 := Nat.pow_le_pow_left h 12
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have times : 12+19*w≤12*r := by
    by_contra! small
    exact (not_lt_of_ge e) (Nat.pow_lt_pow_right (by decide) small)
  have count := odd_le r n
  dsimp only [w] at times
  omega

/-- A verified short horizon for the finite base sharpens the additive
constant. The standard-library replay supplies L=223. -/
theorem short_horizon_recovery {L k t d : ℕ} (base : BaseHorizon L) (short : L≤612)
    (shortfall : 485*(k+oddCount t (3^k))≤306*(t+17)+d) (width : 4934*d≤t+17) :
    ∃ u, t≤u ∧ u≤t+L+2*((d+126)/127) ∧ Pass k u := by
  have close : Near k t := (near_iff k t).mpr (by omega)
  have witness : ∃ r≤L, landing r (landing t (3^k))=1 ∧
      485*oddCount r (landing t (3^k))≤306*r := by
    by_cases one : landing t (3^k)=1
    · exact ⟨0,by omega,one,by simp [oddCount]⟩
    · obtain ⟨r,hr,hit⟩ := near_to_root base close
      have pos := CollatzLateBase.land_pos t (by positivity : 0<3^k)
      exact ⟨r,hr,hit,root_segment_gain hit (by omega) (by omega)⟩
  obtain ⟨r,hr,root,gain⟩ := witness
  let m := (d+126)/127
  have enough : d≤127*m := by dsimp [m]; omega
  have c := add_time t r (3^k)
  have count := (add_time (t+r) (2*m) (3^k)).2
  rw [c.1,root,(laps m).2,c.2] at count
  refine ⟨t+r+2*m,by omega,by dsimp [m]; omega,?_⟩
  unfold Pass
  omega

end CollatzThresholdGap
