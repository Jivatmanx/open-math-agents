import CollatzPowers
import CollatzLateBase

/-!
# Certificates for the half-exponent exceptions

The score below works at any shortcut time. Its finite base is checked in
CollatzLateBase. No assertion that all exceptional powers pass the test is
assumed or proved.
-/
namespace CollatzLatePowers
open CollatzStrongInduction

private theorem add_clock (a b n : ℕ) :
    landing (a+b) n=landing b (landing a n) ∧
    oddCount (a+b) n=oddCount a n+oddCount b (landing a n) := by
  induction a generalizing n with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut n)
    rw [Nat.succ_add]
    simp only [landing,oddCount,h,c,Nat.add_assoc]
    constructor <;> trivial

private theorem root_laps (m : ℕ) :
    landing (2*m) 1=1 ∧ oddCount (2*m) 1=m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := add_clock (2*m) 2 1
    rw [ih.1,ih.2] at h
    have c : landing 2 1=1 ∧ oddCount 2 1=1 := by decide
    rw [c.1,c.2] at h
    simpa only [show 2*(m+1)=2*m+2 by omega] using h

private theorem from_ordinary (t n : ℕ) (hit : run t n=1) : ∃ a, landing a n=1 := by
  induction t generalizing n with
  | zero => exact ⟨0,hit⟩
  | succ t ih =>
    obtain ⟨a,h⟩ := ih (C n) hit
    by_cases even : n%2=0
    · exact ⟨a+1,by simpa [landing,C,shortcut,even] using h⟩
    · have odd : n%2=1 := by omega
      cases a with
      | zero => simp [landing,C,odd] at h; omega
      | succ a =>
        change landing a (shortcut (C n))=1 at h
        have same : shortcut (C n)=shortcut n := by
          simp only [C,shortcut,if_pos (show (3*n+1)%2=0 by omega),if_neg even]
        rw [same] at h
        exact ⟨a+1,h⟩

theorem any_meeting {x y a b : ℕ} (known : Good y) (meet : landing a x=landing b y) :
    Good x := (landing_good a x).mpr (meet ▸ (landing_good b y).mp known)

theorem eventual_meeting_iff {x y : ℕ} (known : Good y) :
    Good x ↔ ∃ a b, landing a x=landing b y := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨t,ht⟩ := known
    obtain ⟨a,ha⟩ := from_ordinary s x hs
    obtain ⟨b,hb⟩ := from_ordinary t y ht
    exact ⟨a,b,ha.trans hb.symm⟩
  · rintro ⟨a,b,h⟩
    exact any_meeting known h

/-- An elementary one-step bound for states outside a certified interval. -/
private theorem local_bound {B p q : ℕ} (pos : 0<B)
    (cal : (3*B+1)^q ≤ 2^p*B^q) {n : ℕ} (high : B≤n) :
    2^q*(shortcut n)^q ≤ 2^(p*(n%2))*n^q := by
  by_cases even : n%2=0
  · rw [←mul_pow,shortcut,if_pos even,show 2*(n/2)=n by omega,even]
    simp
  · have odd : n%2=1 := by omega
    rw [←mul_pow,shortcut,if_neg even,show 2*((3*n+1)/2)=3*n+1 by omega,
      odd,Nat.mul_one]
    have mul : (3*n+1)*B ≤ (3*B+1)*n := by nlinarith only [high]
    have scaled : (3*n+1)^q*B^q ≤ (2^p*n^q)*B^q := calc
      _ ≤ (3*B+1)^q*n^q := by simpa only [mul_pow] using Nat.pow_le_pow_left mul q
      _ ≤ (2^p*B^q)*n^q := Nat.mul_le_mul_right _ cal
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)

private theorem weighted {B p q : ℕ} (pos : 0<B)
    (cal : (3*B+1)^q ≤ 2^p*B^q) (base : Through B)
    (t n : ℕ) (hn : 0<n) (bad : ¬Good n) :
    2^(q*t)*(landing t n)^q ≤ 2^(p*oddCount t n)*n^q := by
  induction t generalizing n with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    have high : B≤n := by by_contra! h; exact bad (base n hn (by omega))
    have h := ih (shortcut n) (CollatzLateBase.step_pos hn) (fun g => bad ((shortcut_good n).mpr g))
    have s := local_bound pos cal high
    calc
      _ = 2^q*(2^(q*t)*(landing t (shortcut n))^q) := by
        rw [landing,Nat.mul_succ,pow_add 2 (q*t) q]; ring
      _ ≤ 2^q*(2^(p*oddCount t (shortcut n))*(shortcut n)^q) := Nat.mul_le_mul_left _ h
      _ = 2^(p*oddCount t (shortcut n))*(2^q*(shortcut n)^q) := by ring
      _ ≤ 2^(p*oddCount t (shortcut n))*(2^(p*(n%2))*n^q) := Nat.mul_le_mul_left _ s
      _ = _ := by rw [oddCount,Nat.mul_add,pow_add]; ring

theorem count_certificate {B p q : ℕ} (pos : 0<B) (qp : 0<q)
    (cal : (3*B+1)^q ≤ 2^p*B^q) (base : Through B)
    (t n : ℕ) (hn : 0<n)
    (certificate : 2^(p*oddCount t n)*n^q ≤ 2^(q*t)*B^q) : Good n := by
  by_contra bad
  have h := (weighted pos cal base t n hn bad).trans certificate
  have powers := Nat.le_of_mul_le_mul_left h (by positivity)
  have small := (Nat.pow_le_pow_iff_left (by omega : q≠0)).mp powers
  exact bad ((landing_good t n).mpr (base _ (CollatzLateBase.land_pos t hn) small))

def Pass (k t : ℕ) := 485*(k+oddCount t (3^k)) ≤ 306*(t+17)

set_option exponentiation.threshold 1024 in
private theorem calibration : (3*(2^17)+1)^306 ≤ 2^485*(2^17)^306 := by decide

set_option exponentiation.threshold 1024 in
theorem power_pass (k t : ℕ) (pass : Pass k t) : Good (3^k) := by
  apply count_certificate (by decide : 0<2^17) (by decide : 0<306) calibration CollatzLateBase.verified
    t _ (by positivity)
  have start : (3^k)^306 ≤ (2^485)^k := by
    have h := Nat.pow_le_pow_left (by decide : 3^306≤2^485) k
    rwa [←pow_mul 3 306 k,Nat.mul_comm 306 k,pow_mul 3 k 306] at h
  calc
    _ ≤ 2^(485*oddCount t (3^k))*(2^485)^k := Nat.mul_le_mul_left _ start
    _ = 2^(485*(k+oddCount t (3^k))) := by
      rw [←pow_mul 2 485 k,Nat.mul_add 485 k (oddCount t (3^k)),
        pow_add 2 (485*k) (485*oddCount t (3^k))]
      exact Nat.mul_comm _ _
    _ ≤ 2^(306*(t+17)) := Nat.pow_le_pow_right (by decide) pass
    _ = _ := by
      rw [Nat.mul_add,pow_add 2 (306*t) (306*17),←pow_mul 2 17 306]

theorem power_score_iff (k : ℕ) :
    Good (3^k) ↔ ∃ t, Pass k t := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨a,ha⟩ := from_ordinary r (3^k) hr
    let m := 485*(k+oddCount a (3^k))
    refine ⟨a+2*m,?_⟩
    have h := (add_clock a (2*m) (3^k)).2
    rw [ha,(root_laps m).2] at h
    unfold Pass
    rw [h]; dsimp only [m]; omega
  · rintro ⟨t,c⟩
    exact power_pass k t c

theorem one_half_odd {k t : ℕ} (late : 8*k≤t)
    (count : 2*oddCount t (3^k)≤t) : Good (3^k) := by
  apply power_pass k t
  unfold Pass
  omega

/-- If the preceding power has arrived at 1 and the upper power never
converges, its odd-count surplus must satisfy this linear inequality at
every later two-step lap. -/
theorem persistent_surplus {j k a : ℕ}
    (earlier : landing a (3^j)=1) (bad : ¬Good (3^k)) (m : ℕ) :
    306*(a+17)+485*oddCount (a+2*m) (3^j)+127*m <
      485*(k+oddCount (a+2*m) (3^k))+485*oddCount a (3^j) := by
  have no : ¬Pass k (a+2*m) := fun h => bad (power_pass k _ h)
  unfold Pass at no
  have low := (add_clock a (2*m) (3^j)).2
  rw [earlier,(root_laps m).2] at low
  omega

theorem late_surplus_step {j k a : ℕ}
    (earlier : landing a (3^j)=1) (m : ℕ)
    (bound : 485*(k+oddCount (a+2*m) (3^k))+485*oddCount a (3^j) ≤
      306*(a+17)+485*oddCount (a+2*m) (3^j)+127*m) : Good (3^k) := by
  by_contra bad
  exact (not_lt_of_ge bound) (persistent_surplus earlier bad m)

def FirstHit (x u : ℕ) : Prop := landing u x=1 ∧ ∀ s<u, landing s x≠1

private theorem future_eq {x y t u : ℕ} (meet : landing t x=landing t y) (ht : t≤u) :
    landing u x=landing u y := by
  have et : t+(u-t)=u := by omega
  have l := (add_clock t (u-t) x).1
  have r := (add_clock t (u-t) y).1
  rw [et,meet] at l
  rw [et] at r
  exact l.trans r.symm

/-- The terminal keys used in the independent check of the negative labels.
Counts are compared with the exponent added on both sides. -/
theorem terminal_class {k j a b : ℕ} (hi : FirstHit (3^k) a) (lo : FirstHit (3^j) b) :
    (∃ t, t≤a ∧ t≤b ∧ landing t (3^k)=landing t (3^j) ∧
       k+oddCount t (3^k)=j+oddCount t (3^j)) ↔
    a=b ∧ k+oddCount a (3^k)=j+oddCount b (3^j) := by
  constructor
  · rintro ⟨t,ha,hb,meet,counts⟩
    have same : a=b := by
      rcases lt_trichotomy a b with h | h | h
      · exact ((lo.2 a h) ((future_eq meet ha).symm.trans hi.1)).elim
      · exact h
      · exact ((hi.2 b h) ((future_eq meet hb).trans lo.1)).elim
    subst b
    have u : t+(a-t)=a := by omega
    have c1 := (add_clock t (a-t) (3^k)).2
    have c2 := (add_clock t (a-t) (3^j)).2
    rw [u,meet] at c1
    rw [u] at c2
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,counts⟩
    exact ⟨a,le_refl _,le_refl _,hi.1.trans lo.1.symm,counts⟩

private theorem tail_small (t x : ℕ) (hx : x≤2) : landing t x≤2 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih =>
    apply ih
    unfold shortcut
    split <;> omega

theorem before_root {x t a : ℕ} (hit : FirstHit x a) (high : 2<landing t x) : t<a := by
  by_contra! h
  have eq := (add_clock a (t-a) x).1
  rw [show a+(t-a)=t by omega,hit.1] at eq
  have bound := tail_small (t-a) 1 (by decide)
  omega

theorem away_at_half {k h : ℕ} (hk : 0<k) (half : 2*h≤k) : 2<landing h (3^k) := by
  have f := CollatzPowers.affine h (3^k)
  have hp : 0<3^(oddCount h (3^k)) := by positivity
  have hl : 1*3^k≤3^(oddCount h (3^k))*3^k := Nat.mul_le_mul_right _ hp
  have h1 : 2^h*2≤2^k := by
    rw [←pow_succ 2 h]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^k<3^k := Nat.pow_lt_pow_left (by decide) (by omega)
  by_contra! small
  have := Nat.mul_le_mul_left (2^h) small
  omega

def Miss (k : ℕ) : Prop :=
  ∀ j<k, ∀ a b, 2*a≤k → 2*b≤k → landing a (3^k)≠landing b (3^j)

theorem miss_iff_deadline (k : ℕ) : Miss k ↔
    ∀ j<k, landing (k/2) (3^k)≠landing (k/2) (3^j) := by
  constructor
  · intro miss j hj
    exact miss j hj _ _ (by omega) (by omega)
  · intro distinct j hj a b ha hb meet
    have left : a≤k/2 := by omega
    have right : b≤k/2 := by omega
    have gap := CollatzPowers.exponent_gap left right meet
    obtain ⟨same,_⟩ := CollatzPowers.short_rigidity (i:=k) (j:=j) left right
      (by omega) (by omega) meet
    subst b
    exact distinct j hj (future_eq meet left)

theorem exceptional_iff (B : ℕ) :
    (∀ k≤B, Good (3^k)) ↔ (∀ k≤B, 0<k → Miss k → ∃ t, Pass k t) := by
  constructor
  · intro all k h _ _
    exact (power_score_iff k).mp (all k h)
  · intro rest k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro bound
      by_cases zero : k=0
      · simpa [zero] using good_one
      by_cases late : Miss k
      · exact (power_score_iff k).mpr (rest k bound (by omega) late)
      · unfold Miss at late
        push Not at late
        obtain ⟨j,hj,a,b,_,_,meet⟩ := late
        exact any_meeting (ih j hj (by omega)) meet

end CollatzLatePowers
