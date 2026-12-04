import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Early intersections of two adjacent positive Collatz trajectories

The ordinary-map horizon theorem is unconditional. The unrestricted
shortcut-map theorem takes an explicit consequence of Rhin's published
estimate. Its finite-clock variant uses only integer arithmetic.
-/

namespace CollatzEarlyIntersections

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def state : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => step (state j x)

def grade : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => grade j x + state j x % 2

theorem path_bound (j x : ℕ) :
    grade j x ≤ j ∧ ∃ c : ℕ,
      2^j * state j x = 3^(grade j x)*x + c ∧
      c + 2^j ≤ 2^(j-grade j x)*3^(grade j x) ∧ (0 < grade j x → 0 < c) := by
  induction j with
  | zero => simp [grade, state]
  | succ j ih =>
    obtain ⟨hle,c,hval,hbound,hpos⟩ := ih
    by_cases hbit : state j x % 2 = 0
    · have hg : grade (j+1) x = grade j x := by simp [grade,hbit]
      have hs : 2*state (j+1) x=state j x := by
        simp only [state,step,if_pos hbit]; omega
      have hd : j+1-grade j x=(j-grade j x)+1 := by omega
      rw [hg,hd, pow_succ 2 j, pow_succ 2 (j-grade j x)]
      refine ⟨by omega, c, ?_, ?_, hpos⟩
      · linear_combination hval + 2^j * hs
      · nlinarith only [hbound,Nat.zero_le c]
    · have hb : state j x % 2=1 := by omega
      have hg : grade (j+1) x=grade j x+1 := by simp only [grade,hb]
      have hs : 2*state (j+1) x=3*state j x+1 := by
        simp only [state,step,if_neg hbit]; omega
      rw [hg,show j+1-(grade j x+1)=j-grade j x by omega, pow_succ 2 j, pow_succ 3 (grade j x)]
      refine ⟨by omega, 3*c+2^j, ?_, ?_, fun _ => by positivity⟩
      · linear_combination 3 * hval + 2^j * hs
      · nlinarith only [hbound]

/-- Enclose two neighboring inputs using the same left endpoint n. -/
structure Box (n y j p : ℕ) : Prop where
  count_le : p ≤ j
  residual : ∃ u : ℕ, 2^j*y=3^p*n+u ∧ u+2^j ≤ 3^p*(1+2^(j-p)) ∧
    u ≤ 3^p*2^j ∧ (0<j → u<3^p*2^j) ∧ (0<p → 0<u)

theorem path_box (n j offset : ℕ) (hd : offset ≤ 1) :
    Box n (state j (n+offset)) j (grade j (n+offset)) := by
  obtain ⟨hp,c,hv,hc,hcpos⟩ := path_bound j (n+offset)
  let p := grade j (n+offset)
  change p ≤ j at hp
  change 2^j * state j (n+offset) = 3^p*(n+offset)+c at hv
  change c+2^j ≤ 2^(j-p)*3^p at hc
  let u := c+3^p*offset
  have hu : u+2^j ≤ 3^p*(1+2^(j-p)) := by
    dsimp only [u]
    nlinarith only [hc,Nat.mul_le_mul_left (3^p) hd]
  have hstrict (hj : 0<j) : u<3^p*2^j := by
    by_cases hz : p=0
    · rw [hz] at hu ⊢
      simp only [pow_zero,Nat.sub_zero,one_mul] at hu ⊢
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ j by omega)
      omega
    · have hjp : 2^j = 2^(j-p)*2^p := by rw [← pow_add, Nat.sub_add_cancel hp]
      have htw : 2 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤p by omega)
      have hh : 1+2^(j-p) ≤ 2^j := by
        rw [hjp]
        nlinarith only [Nat.mul_le_mul_left (2^(j-p)) htw, Nat.one_le_two_pow (n:=j-p)]
      have hmul := Nat.mul_le_mul_left (3^p) hh
      have hjpos : 0 < 2^j := by positivity
      omega
  refine ⟨hp,u,?_,hu,?_,hstrict,fun h => ?_⟩
  · dsimp only [u]; linear_combination hv
  · by_cases hj : j=0
    · have hz : p=0 := by omega
      change u ≤ 3^p*2^j
      rw [hz,hj]
      simpa [hz,hj] using hu
    · exact (hstrict (by omega)).le
  · dsimp only [u]
    have := hcpos h
    omega

/-- A direct real-logarithm consequence of Rhin's effective estimate (1987).
It is a hypothesis of the unrestricted kernel theorem, never a declared axiom. -/
def RhinInput : Prop := ∀ a b : ℕ, 256 ≤ b → a ≤ 2*b → 3^b < 2^a →
  (1:ℝ) ≤ (2*(b:ℝ))^14 * Real.log ((2:ℝ)^a / (3:ℝ)^b)

def PowerCases (a b : ℕ) : Prop := (a=2 ∧ b=1) ∨ (a=5 ∧ b=3) ∨ (a=8 ∧ b=5)

instance (a b : ℕ) : Decidable (PowerCases a b) := by unfold PowerCases; infer_instance

private theorem poly_double (b : ℕ) (hb : 256 ≤ b) :
    (2*(b+1))^14 ≤ 2*(2*b)^14 := by
  have h : 256*(2*(b+1)) ≤ 257*(2*b) := by omega
  have h14 := Nat.pow_le_pow_left h 14
  rw [mul_pow 256 (2*(b+1)) 14, mul_pow 257 (2*b) 14] at h14
  have hc : 257^14 ≤ 2*256^14 := by decide
  have h' := h14.trans (Nat.mul_le_mul_right ((2*b)^14) hc)
  have eq : 2*256^14*(2*b)^14 = 256^14*(2*(2*b)^14) := by ring
  rw [eq] at h'
  exact Nat.le_of_mul_le_mul_left h' (by decide)

private theorem exp_beats_poly (b : ℕ) (hb : 256 ≤ b) : 2*(2*b)^14 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have ht := poly_double b hb
    rw [pow_succ 2 b]
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 1024 in
private theorem small_table : ∀ i : Fin 256, 0 < i.val →
  let c := Nat.log2 (3^i.val)
  2^c ≤ 3^i.val ∧ 3^i.val < 2^(c+1) ∧
    ((2^(c+1)-3^i.val)*2^i.val < 2*3^i.val → PowerCases (c+1) i.val) := by
  decide

theorem small_power_gap {a b : ℕ} (hb : 0 < b) (cap : b<256)
    (pos : 3^b<2^a) (gap : (2^a-3^b)*2^b < 2*3^b) : PowerCases a b := by
  let c := Nat.log2 (3^b)
  obtain ⟨hc1,hc2,ht⟩ := small_table ⟨b,cap⟩ hb
  change 2^c ≤ 3^b at hc1
  change 3^b < 2^(c+1) at hc2
  have hx : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have hg := Nat.mul_le_mul_left (2^a-3^b) hx
  have hlo : c < a := by
    by_contra h
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show a≤c by omega)
    omega
  have hhi : a ≤ c+1 := by
    by_contra h
    have ha := Nat.pow_le_pow_right (by decide : 0<2) (show (c+1)+1≤a by omega)
    rw [pow_succ] at ha
    omega
  have he : a=c+1 := by omega
  subst a
  exact ht gap

theorem power_gap (rhin : RhinInput) {a b : ℕ} (hb : 0 < b)
    (pos : 3^b<2^a) (gap : (2^a-3^b)*2^b < 2*3^b) : PowerCases a b := by
  by_cases cap : b<256
  · exact small_power_gap hb cap pos gap
  have h256 : 256 ≤ b := by omega
  have h2 : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have hmul := Nat.mul_le_mul_left (2^a-3^b) h2
  have ha : a ≤ 2*b := by
    by_contra h
    have ht := Nat.pow_le_pow_right (by decide : 0<2) (show 2*b+1≤a by omega)
    rw [pow_succ,pow_mul] at ht
    have h4 := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) b
    omega
  have hr := rhin a b h256 ha pos
  have hl := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^a / 3^b by positivity)
  have hpoly : 0 ≤ (2*(b:ℝ))^14 := by positivity
  have hz := hr.trans (mul_le_mul_of_nonneg_left hl hpoly)
  have heq : (2:ℝ)^a/3^b-1=(2^a-3^b)/3^b := by field_simp
  rw [heq,←mul_div_assoc] at hz
  have hR := (le_div_iff₀ (show 0<(3:ℝ)^b by positivity)).mp hz
  rw [one_mul] at hR
  have hN : 3^b ≤ (2*b)^14*(2^a-3^b) := by
    exact_mod_cast (by simpa [Nat.cast_sub pos.le] using hR :
      (3:ℝ)^b ≤ (2*(b:ℝ))^14*((2^a-3^b : ℕ):ℝ))
  have hh := Nat.mul_le_mul_right (2^a-3^b) (exp_beats_poly b h256)
  have hh' := Nat.mul_le_mul_left 2 hN
  exfalso
  nlinarith only [hh, hh', gap]

/-- It is enough to know the small power-gap classification through the given clock. -/
def GapsThrough (M : ℕ) : Prop := ∀ a b : ℕ, 0<b → b≤M → 3^b<2^a →
    (2^a-3^b)*2^b < 2*3^b → PowerCases a b

private theorem four_dominates {b : ℕ} (hb : 5≤b) : 4*3^b≤4^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ 3 b,pow_succ 4 b]
    omega

private theorem ordered_boxes {n y j k p q : ℕ} (gaps : GapsThrough j ∨ 2^(j+p)≤2*n)
    (left : Box n y j p) (right : Box n y k q) (hk : k≤j) (hn : 2^j≤n) :
    (j=k ∧ p=q) ∨ (j=2 ∧ k=0 ∧ p=1 ∧ q=0 ∧ (n=4 ∨ n=5)) := by
  obtain ⟨hpj,u,hu,huc,hule,hus,hupos⟩ := left
  obtain ⟨hqk,v,hv,hvc,hvle,hvs,hvpos⟩ := right
  let a := j-k
  have hj : j=k+a := by dsimp [a]; omega
  have htime : 2^j = 2^a * 2^k := by rw [hj,pow_add,Nat.mul_comm]
  have hrel : 3^p*n+u=2^a*(3^q*n+v) := by
    rw [← hu,← hv,htime]; ring
  by_cases hpq : p≤q
  · by_cases hsame : j=k ∧ p=q
    · exact Or.inl hsame
    let b := q-p
    have hq : q=p+b := by dsimp [b]; omega
    have hj0 : 0<j := by omega
    have hm : 2 ≤ 2^a*3^b := by
      by_cases ha : a=0
      · have hb : 0<b := by omega
        have h3 : 3 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0<3) hb
        simpa [ha] using (show 2≤3^b by omega)
      · have h2 : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a by omega)
        have h3 : 1 ≤ 3^b := (show 0 < 3^b by positivity)
        nlinarith only [h2, Nat.mul_le_mul_left (2^a) h3]
    rw [hq,pow_add] at hrel
    exfalso
    nlinarith only [hrel, Nat.mul_le_mul_right (3^p*n) hm,
      Nat.mul_le_mul_left (3^p) hn, hus hj0, Nat.zero_le (2^a*v)]
  let b := p-q
  have hb : 0<b := by dsimp [b]; omega
  have hp : p=q+b := by dsimp [b]; omega
  have hrel' := hrel
  rw [hp,pow_add] at hrel'
  have hne : 2^a ≠ 3^b := by
    intro he
    have hd : 3 ∣ 2^a := he ▸ dvd_pow_self 3 (by omega)
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hlt : 3^b<2^a := by
    by_contra h
    have hm : 2^a+1 ≤ 3^b := by omega
    have hl := Nat.mul_le_mul_left (3^q) hn
    rw [htime] at hl
    nlinarith only [hrel', Nat.mul_le_mul_right (3^q*n) hm, hl,
      Nat.mul_le_mul_left (2^a) hvle, hupos (by omega)]
  have hab : b<a := by
    by_contra h
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show a≤b by omega)
    have h3 := Nat.pow_le_pow_left (show 2≤3 by decide) b
    omega
  let D := 2^a-3^b
  have hd : 2^a=3^b+D := by dsimp [D]; omega
  have hbal : 3^q*D*n+2^a*v=u := by
    have := congrArg (fun z : ℕ => z*(3^q*n)) hd
    nlinarith only [this,hrel']
  have hsize : (3^q*D+1)*2^j ≤ 3^p*(1+2^(j-p)) := by
    nlinarith only [huc,hbal,Nat.mul_le_mul_left (3^q*D) hn,Nat.zero_le (2^a*v)]
  have hred : D*2^j < 3^b*(1+2^(j-p)) := by
    rw [show 3^p=3^q*3^b by rw [hp,pow_add]] at hsize
    apply Nat.lt_of_mul_lt_mul_left (a:=3^q)
    nlinarith only [hsize, show 0<2^j by positivity]
  have hjpow : 2^j = 2^p * 2^(j-p) := by rw [←pow_add]; congr 1; omega
  have hbasic : D*2^p < 2*3^b := by
    have hw := Nat.one_le_two_pow (n:=j-p)
    have he := Nat.mul_le_mul_left (3^b) (show 1+2^(j-p) ≤ 2*2^(j-p) by omega)
    rw [hjpow] at hred
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(j-p))
    nlinarith only [hred,he]
  have hbits : j-p=(k-q)+(a-b) := by omega
  have hstrong : D*2^a < 3^b*(1+2^(a-b)) := by
    have h1 : 2^(k-q) ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have h2 : 1+2^(j-p) ≤ 2^k*(1+2^(a-b)) := by
      rw [hbits,pow_add]
      nlinarith only [Nat.one_le_two_pow (n:=k), Nat.mul_le_mul_right (2^(a-b)) h1]
    have he := Nat.mul_le_mul_left (3^b) h2
    rw [htime] at hred
    apply Nat.lt_of_mul_lt_mul_right (a:=2^k)
    nlinarith only [hred,he]
  have hh := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) (show b≤p by omega))
  have hc : PowerCases a b := by
    rcases gaps with gap | slack
    · exact gap a b hb (by omega) hlt (hh.trans_lt hbasic)
    have htop : 3^q*D*n < 2*3^p*2^(j-p) := by
      have hw := Nat.one_le_two_pow (n:=j-p)
      have he := Nat.mul_le_mul_left (3^p) (show 1+2^(j-p)≤2*2^(j-p) by omega)
      have hpos : 0<2^j := by positivity
      nlinarith only [huc, hbal, he, hpos, Nat.zero_le (2^a*v)]
    have hs : 2^(j-p)*(2^p*2^p) ≤ 2*n := by
      calc
        _ = 2^(j+p) := by rw [pow_add 2 j p, hjpow]; ring
        _ ≤ _ := slack
    have hraw : D*(2^p*2^p) < 4*3^b := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^q*2^(j-p))
      rw [show 3^p=3^q*3^b by rw [hp,pow_add]] at htop
      nlinarith only [Nat.mul_le_mul_left (3^q*D) hs, htop]
    have hdpos : 1 ≤ D := by dsimp [D]; omega
    have hle := Nat.pow_le_pow_right (by decide : 0<2) (show b≤p by omega)
    have h4b : 4^b ≤ D*(2^p*2^p) := by
      calc
        4^b = 2^b*2^b := by rw [←mul_pow]; rfl
        _ ≤ 2^p*2^p := Nat.mul_le_mul hle hle
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^p*2^p) hdpos
    have hb5 : b<5 := by
      by_contra h
      have := four_dominates (show 5≤b by omega)
      omega
    exact small_power_gap hb (by omega) hlt (hh.trans_lt hbasic)
  rcases hc with ⟨ha,hb'⟩ | ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · have hD : D=1 := by simp [D,ha,hb']
    rw [hD,hb'] at hbasic
    norm_num at hbasic
    have hp2 : p≤2 := by
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤p by omega)
      norm_num at this
      omega
    have hshape : j=k+2 := by omega
    have h4 : 2^j = 4*2^k := by rw [hshape,pow_add]; ring
    have hq : q=0 := by
      by_contra h
      have hq1 : q=1 := by omega
      have hp' : p=2 := by omega
      rw [hq1,hp',hD,h4,show j-2=k by omega] at hsize
      norm_num at hsize
      have h2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
      omega
    have hp1 : p=1 := by omega
    have hpow : 2^(j-p)=2*2^k := by rw [show j-p=k+1 by omega,pow_succ,Nat.mul_comm]
    rw [hq,hD] at hbal
    rw [hpow,hp1,h4] at huc
    norm_num at huc hbal
    rw [h4] at hn
    have hnu : n≤u := by omega
    have hk0 : k=0 := by
      by_contra h
      have h2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
      omega
    rw [hk0] at hn huc
    norm_num at hn huc
    exact Or.inr ⟨by omega,hk0,hp1,hq,by omega⟩
  · norm_num [D,ha,hb'] at hstrong
  · norm_num [D,ha,hb'] at hstrong

def Balanced (n j k : ℕ) : Prop := j=k ∧ grade j n=grade k (n+1)

theorem classify_with_gap {n j k : ℕ} (gaps : GapsThrough (max j k) ∨
    (2^(j+grade j n)≤2*n ∧ 2^(k+grade k (n+1))≤2*n))
    (hj : 2^j≤n) (hk : 2^k≤n) (hit : state j n = state k (n+1)) :
    Balanced n j k ∨ ((n=4 ∨ n=5) ∧ j=0 ∧ k=2) := by
  have h0 : Box n (state j n) j (grade j n) := by simpa using path_box n j 0 (by decide)
  have h1 := path_box n k 1 (by decide)
  rw [←hit] at h1
  by_cases horder : k≤j
  · rw [max_eq_left horder] at gaps
    rcases ordered_boxes (gaps.imp_right And.left) h0 h1 horder hj with good | ⟨rfl,rfl,_,_,hn⟩
    · exact Or.inl good
    · rcases hn with rfl|rfl <;> norm_num [state,step] at hit
  · have hjk : j≤k := by omega
    rw [max_eq_right hjk] at gaps
    rcases ordered_boxes (gaps.imp_right And.right) h1 h0 hjk hk with good | ⟨hk',hj',_,_,hn⟩
    · exact Or.inl ⟨good.1.symm,good.2.symm⟩
    · exact Or.inr ⟨hn,hj',hk'⟩

theorem adjacent_digit_horizon (rhin : RhinInput) {n j k : ℕ}
    (hj : 2^j≤n) (hk : 2^k≤n) (hit : state j n=state k (n+1)) :
    Balanced n j k ∨ ((n=4 ∨ n=5) ∧ j=0 ∧ k=2) :=
  classify_with_gap (Or.inl (fun _ _ hb _ hp hg => power_gap rhin hb hp hg)) hj hk hit

theorem adjacent_upto_255 {n j k : ℕ} (jc : j<256) (kc : k<256)
    (hj : 2^j≤n) (hk : 2^k≤n) (hit : state j n=state k (n+1)) :
    Balanced n j k ∨ ((n=4 ∨ n=5) ∧ j=0 ∧ k=2) :=
  classify_with_gap (Or.inl (fun _ _ hb hc hp hg => small_power_gap hb (by omega) hp hg)) hj hk hit

theorem two_exceptions : state 0 4=state 2 5 ∧ state 0 5=state 2 6 ∧
    ¬ Balanced 4 0 2 ∧ ¬ Balanced 5 0 2 := by unfold Balanced; decide

def ordinary (x : ℕ) : ℕ := if x%2=0 then x/2 else 3*x+1

def rawState : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => ordinary (rawState h x)

def rawGrade : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => rawGrade h x + rawState h x % 2

private inductive Phase (x : ℕ) : ℕ → ℕ → ℕ → Prop where
  | full (t : ℕ) : Phase x (state t x) (t+grade t x) (grade t x)
  | inserted (t : ℕ) (ho : state t x % 2=1) :
      Phase x (3*state t x+1) (t+grade t x+1) (grade t x+1)

private theorem phase_step {x y h p : ℕ} (ph : Phase x y h p) :
    Phase x (ordinary y) (h+1) (p+y%2) := by
  cases ph with
  | full t =>
    by_cases he : state t x % 2=0
    · have hval : state (t+1) x=ordinary (state t x) := by simp [state,step,ordinary,he]
      have hg : grade (t+1) x=grade t x := by simp [grade,he]
      have ht := Phase.full (x:=x) (t+1)
      rw [hval,hg] at ht
      simpa only [he,Nat.add_zero,show t+1+grade t x=t+grade t x+1 by omega] using ht
    · have ho : state t x % 2=1 := by omega
      simpa [ordinary,ho] using Phase.inserted t ho
  | inserted t ho =>
    have he : (3*state t x+1)%2=0 := by omega
    have hg : grade (t+1) x=grade t x+1 := by simp [grade,ho]
    have hval : state (t+1) x=ordinary (3*state t x+1) := by
      simp [state,step,ordinary,he,ho]
    have ht := Phase.full (x:=x) (t+1)
    rw [hg,hval] at ht
    simpa only [he,Nat.add_zero,show t+1+(grade t x+1)=t+grade t x+1+1 by omega] using ht

private theorem raw_phase (h x : ℕ) : Phase x (rawState h x) h (rawGrade h x) := by
  induction h with
  | zero => exact Phase.full 0
  | succ h ih => exact phase_step ih

/-- A common even landing of size at least four may be the intermediate value
of a shortcut odd step. One more ordinary halving aligns both records. -/
private def extra (y : ℕ) : ℕ := if y%2=0 ∧ 4≤y then 1 else 0

private def alignedValue (y : ℕ) : ℕ := if y%2=0 ∧ 4≤y then y/2 else y

private theorem phase_clock {n x y h p : ℕ} (ph : Phase x y h p) (hx : x≤n+1) (hclock : 2^h≤n) :
    ∃ t, state t x=alignedValue y ∧ grade t x=p ∧ t+p=h+extra y ∧ 2^t≤n := by
  cases ph with
  | full t =>
    by_cases he : state t x%2=0 ∧ 4≤state t x
    · have hg : grade (t+1) x=grade t x := by simp [grade,he.1]
      have hd : 2^(t+1)≤n := by
        by_cases hp : grade t x=0
        · obtain ⟨_,A,hv,ha,_⟩ := path_bound t x
          rw [hp] at hv ha
          simp only [pow_zero,Nat.sub_zero,mul_one,one_mul] at hv ha
          have hA : A=0 := by omega
          rw [hA,Nat.add_zero] at hv
          have hm := Nat.mul_le_mul_left (2^t) he.2
          rw [pow_succ]
          have ht : 0<2^t := by positivity
          omega
        · exact (Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤t+grade t x by omega)).trans hclock
      refine ⟨t+1, ?_, hg, ?_, hd⟩
      · simp [state,step,alignedValue,he]
      · simp only [extra,if_pos he]; omega
    · refine ⟨t,by simp [alignedValue,he],rfl,by simp [extra,he],?_⟩
      exact (Nat.pow_le_pow_right (by decide : 0<2) (show t≤t+grade t x by omega)).trans hclock
  | inserted t ho =>
    have he : (3*state t x+1)%2=0 ∧ 4≤3*state t x+1 := by omega
    refine ⟨t+1,?_,by simp [grade,ho],?_,?_⟩
    · simp [state,step,ho,alignedValue,he]
    · simp only [extra,if_pos he]; omega
    · exact (Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤t+grade t x+1 by omega)).trans hclock

/-- No external logarithmic estimate is needed for the original ordinary map. -/
theorem ordinary_adjacent_digit_horizon {n j k : ℕ} (hj : 2^j≤n) (hk : 2^k≤n)
    (hit : rawState j n=rawState k (n+1)) :
    j=k ∧ rawGrade j n=rawGrade k (n+1) := by
  by_cases hn : n<6
  · have h3j : j<3 := by
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤j by omega)
      omega
    have h3k : k<3 := by
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k by omega)
      omega
    have small : ∀ n : Fin 6, ∀ j k : Fin 3, 2^j.val≤n.val → 2^k.val≤n.val →
        rawState j.val n.val=rawState k.val (n.val+1) →
        j.val=k.val ∧ rawGrade j.val n.val=rawGrade k.val (n.val+1) := by decide
    exact small ⟨n,hn⟩ ⟨j,h3j⟩ ⟨k,h3k⟩ hj hk hit
  obtain ⟨t,ht,hp,htc,htn⟩ := phase_clock (raw_phase j n) (show n≤n+1 by omega) hj
  obtain ⟨s,hs,hq,hsc,hsn⟩ := phase_clock (raw_phase k (n+1)) (le_refl _) hk
  have he (y : ℕ) : extra y ≤ 1 := by unfold extra; split <;> decide
  have hpad {i p v : ℕ} (h : i+p≤v+1) (hbase : 2^v≤n) : 2^(i+p)≤2*n := by
    have hl := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow_succ] at hl
    omega
  have hts : 2^(t+grade t n)≤2*n := hpad (by rw [hp,htc]; have := he (rawState j n); omega) hj
  have hss : 2^(s+grade s (n+1))≤2*n := hpad (by rw [hq,hsc]; have := he (rawState k (n+1)); omega) hk
  have hsmeet : state t n=state s (n+1) := by rw [ht,hit,hs]
  rcases classify_with_gap (Or.inr ⟨hts,hss⟩) htn hsn hsmeet with ⟨ht',hg⟩ | ⟨hsmall,_,_⟩
  · rw [hp,hq] at hg
    rw [hit] at htc
    exact ⟨by omega,hg⟩
  · omega

private theorem raw_add (x a b : ℕ) : rawState (a+b) x = rawState b (rawState a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg ordinary ih

private theorem raw_halve_first (t x : ℕ) : rawState (t+1) (2*x) = rawState t x := by
  rw [Nat.add_comm t 1,raw_add]
  simp [rawState,ordinary]

private theorem raw_halve_pow (t x : ℕ) : rawState t (2^t*x) = x := by
  induction t with
  | zero => simp [rawState]
  | succ t ih =>
    rw [show 2^(t+1)*x=2*(2^t*x) by rw [pow_succ]; ring, raw_halve_first, ih]

private theorem raw_template (r : ℕ) :
    rawState 4 (8*r+4)=3*r+2 ∧ rawState 4 (8*r+5)=3*r+2 := by
  have h1 : ordinary (8*r+4) = 4*r+2 := by rw [ordinary,if_pos (by omega)]; omega
  have h2 : ordinary (4*r+2) = 2*r+1 := by rw [ordinary,if_pos (by omega)]; omega
  have h3 : ordinary (2*r+1) = 6*r+4 := by rw [ordinary,if_neg (by omega)]; ring
  have h4 : ordinary (6*r+4) = 3*r+2 := by rw [ordinary,if_pos (by omega)]; omega
  have h5 : ordinary (8*r+5) = 24*r+16 := by rw [ordinary,if_neg (by omega)]; ring
  have h6 : ordinary (24*r+16) = 12*r+8 := by rw [ordinary,if_pos (by omega)]; omega
  have h7 : ordinary (12*r+8) = 6*r+4 := by rw [ordinary,if_pos (by omega)]; omega
  constructor <;> simp [rawState,h1,h2,h3,h4,h5,h6,h7]

/-- At horizon floor(log_2(n))+4 there are arbitrarily large actual unequal-clock
meetings. The indices below are H+1 and H+4 where H = 2*i+4. -/
theorem ordinary_four_extra_sharp (i : ℕ) :
    ∃ n, 2^(2*i+4)≤n ∧ n<2^(2*i+5) ∧
      rawState (2*i+5) n=4 ∧ rawState (2*i+8) (n+1)=4 := by
  let s := 2*i+3
  have hm := Nat.ModEq.mul_right 8 (Nat.ModEq.pow i (by decide : 2^2 ≡ 1 [MOD 3]))
  have he : 2^s = (2^2)^i*8 := by dsimp only [s]; rw [pow_add,pow_mul]; rfl
  have hmod : 2^s % 3=2 := by simpa [he,Nat.ModEq] using hm
  let r := (2^s)/3
  have hval : 3*r+2=2^s := by dsimp only [r]; omega
  let n := 8*r+4
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hge : 2^2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
  have hlo : 2^(2*i+4) = 2^s*2 := by rw [show 2*i+4=s+1 by rfl,pow_succ]
  have hhi : 2^(2*i+5) = 2^s*4 := by rw [show 2*i+5=s+2 by rfl,pow_add]; rfl
  have tail : rawState (s-2) (2^s)=4 := by
    have hpow : 2^s=2^(s-2)*4 := by
      calc
        2^s=2^((s-2)+2) := congrArg (fun t : ℕ => 2^t) (show s=(s-2)+2 by omega)
        _ = _ := by rw [pow_add]; rfl
    rw [hpow,raw_halve_pow]
  have hdate : 2*i+5 = 4+(s-2) := by dsimp [s]; omega
  have hleft : rawState (2*i+5) n=4 := by
    rw [hdate,raw_add]; dsimp only [n]; rw [(raw_template r).1,hval,tail]
  have hright : rawState (2*i+5) (n+1)=4 := by
    rw [hdate,raw_add,show n+1=8*r+5 by rfl,(raw_template r).2,hval,tail]
  refine ⟨n,?_,?_,hleft,?_⟩
  · rw [hlo]; dsimp [n]; omega
  · rw [hhi]; dsimp [n]; omega
  · rw [show 2*i+8=(2*i+5)+3 by omega,raw_add,hright]
    decide

theorem no_early_return (rhin : RhinInput) {n j k : ℕ} (hk : k<j)
    (hn : 2^j≤n) : state j n ≠ state k n := by
  intro h
  have h0 : Box n (state j n) j (grade j n) := by simpa using path_box n j 0 (by decide)
  have h1 : Box n (state k n) k (grade k n) := by simpa using path_box n k 0 (by decide)
  rw [←h] at h1
  have hg : GapsThrough j := fun _ _ hb _ hp hd => power_gap rhin hb hp hd
  rcases ordered_boxes (Or.inl hg) h0 h1 hk.le hn with good | ⟨rfl,rfl,_,_,hn'⟩
  · omega
  · rcases hn' with rfl | rfl <;> norm_num [state,step] at h

/-- Independently chosen arrival clocks at a common state of a whole
consecutive block already agree, including their odd counts. -/
theorem block_clocks (rhin : RhinInput) {n D y : ℕ} (hn : 6≤n) (clock : ℕ → ℕ)
    (budget : ∀ i≤D, 2^(clock i)≤n) (hits : ∀ i≤D, state (clock i) (n+i)=y) :
    ∀ i≤D, clock i=clock 0 ∧ grade (clock i) (n+i)=grade (clock 0) n := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hip : i≤D := by omega
    have hs : state (clock i) (n+i) = state (clock (i+1)) ((n+i)+1) := by
      rw [hits i hip, Nat.add_assoc, hits (i+1) hi]
    have h := adjacent_digit_horizon rhin (le_trans (budget i hip) (Nat.le_add_right ..))
      (le_trans (budget (i+1) hi) (Nat.le_add_right ..)) hs
    rcases h with ⟨hc,hg⟩ | ⟨small,_,_⟩
    · obtain ⟨ht,hp⟩ := ih hip
      exact ⟨hc.symm.trans ht, by simpa only [Nat.add_assoc] using hg.symm.trans hp⟩
    · omega

/-- A high endpoint prevents a long prefix from spending too many steps merely halving. -/
theorem even_cap {x n j M E : ℕ} (hx : x≤n) (hz : n≤state j x) (hclock : j≤M)
    (hE : E≤M) (hbudget : 3^(M-E) ≤ 2^M) (hscale : 2*2^E≤n) :
    j-grade j x ≤ E := by
  obtain ⟨hp,c,hv,hc,_⟩ := path_bound j x
  let p := grade j x
  change p ≤ j at hp
  change 2^j*state j x = 3^p*x+c at hv
  change c+2^j ≤ 2^(j-p)*3^p at hc
  change j-p ≤ E
  by_contra hn
  have hu : p≤M-E := by omega
  let u := M-E-p
  have h3 : 3^(M-E)=3^p*3^u := by rw [←pow_add]; congr 1; dsimp [u]; omega
  have h2 : 2^M=2^E*2^p*2^u := by rw [←pow_add,←pow_add]; congr 1; dsimp [u]; omega
  have hgain : 3^p ≤ 2^E*2^p := by
    rw [h3,h2] at hbudget
    have h23 := Nat.mul_le_mul_left (3^p) (Nat.pow_le_pow_left (show 2≤3 by decide) u)
    exact Nat.le_of_mul_le_mul_right (h23.trans hbudget) (by positivity)
  have hstep : 2^(E+1)≤2^(j-p) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hden : 2^j=2^p*2^(j-p) := by rw [←pow_add]; congr 1; omega
  have hsmall : 2*3^p≤2^j := by
    rw [pow_succ] at hstep
    rw [hden]
    nlinarith only [hgain, Nat.mul_le_mul_left (2^p) hstep]
  have herr : c+2^j ≤ 2^E*2^j := by
    calc
      c+2^j ≤ 2^(j-p)*3^p := hc
      _ ≤ 2^(j-p)*(2^E*2^p) := Nat.mul_le_mul_left (2^(j-p)) hgain
      _ = 2^E*2^j := by rw [hden]; ring
  have hpos : 0<2^j := by positivity
  nlinarith only [hv, herr, hpos,
    Nat.mul_le_mul_right x hsmall, Nat.mul_le_mul_left (2^j) hx,
    Nat.mul_le_mul_left (2^j) hz, Nat.mul_le_mul_right (2^j) hscale]

/-- Exact source interval for a witness m to an intersection above n.
The rational center is 2^k * 3^grade(j,n) * n / (2^j * 3^grade(k,m)). -/
theorem source_band {m n j k M E : ℕ} (hm : m≤n) (hj : j≤M) (hk : k≤M)
    (hE : E≤M) (hbudget : 3^(M-E)≤2^M) (hscale : 2*2^E≤n)
    (hit : state j n=state k m) (hheight : n≤state j n) :
    (2^k*3^(grade j n))*n < (2^j*3^(grade k m))*(m+2^E) ∧
    (2^j*3^(grade k m))*m < (2^k*3^(grade j n))*(n+2^E) := by
  have he := even_cap (le_refl n) hheight hj hE hbudget hscale
  have hf := even_cap hm (hit ▸ hheight) hk hE hbudget hscale
  obtain ⟨_,A,ha,ha',_⟩ := path_bound j n
  obtain ⟨_,B,hb,hb',_⟩ := path_bound k m
  have hA : A < 2^E * 3^(grade j n) := by
    have hh := Nat.mul_le_mul_right (3^(grade j n)) (Nat.pow_le_pow_right (by decide : 0<2) he)
    have hp : 0<2^j := by positivity
    omega
  have hB : B < 2^E * 3^(grade k m) := by
    have hh := Nat.mul_le_mul_right (3^(grade k m)) (Nat.pow_le_pow_right (by decide : 0<2) hf)
    have hp : 0<2^k := by positivity
    omega
  have hbal : 2^k*(3^(grade j n)*n+A) = 2^j*(3^(grade k m)*m+B) := by
    rw [← ha, ← hb, hit]; ring
  constructor
  · have hlt := Nat.mul_lt_mul_of_pos_left hB (show 0<2^j by positivity)
    nlinarith only [hbal,hlt,Nat.zero_le (2^k*A)]
  · have hlt := Nat.mul_lt_mul_of_pos_left hA (show 0<2^k by positivity)
    nlinarith only [hbal,hlt,Nat.zero_le (2^j*B)]

private def Apart (A B : ℕ) : Prop := A=B ∨ 1011*A≤1000*B ∨ 1011*B≤1000*A

private instance (A B : ℕ) : Decidable (Apart A B) := by unfold Apart; infer_instance

private theorem Apart.sym {A B : ℕ} (h : Apart A B) : Apart B A := by
  rcases h with e|l|r
  · exact Or.inl e.symm
  · exact Or.inr (Or.inr l)
  · exact Or.inr (Or.inl r)

private theorem Apart.scale {A B : ℕ} (h : Apart A B) (c : ℕ) : Apart (c*A) (c*B) := by
  rcases h with e|l|r
  · exact Or.inl (congrArg (c*·) e)
  · exact Or.inr (Or.inl (by nlinarith only [Nat.mul_le_mul_left c l]))
  · exact Or.inr (Or.inr (by nlinarith only [Nat.mul_le_mul_left c r]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem apart70 : ∀ a b : Fin 71, Apart (2^a.val) (3^b.val) := by decide

private theorem slope70_ordered {j k p q : ℕ} (hk : k≤j) (hj : j≤70) (hp : p≤70)
    (hq : q≤70) : Apart (2^k*3^p) (2^j*3^q) := by
  have h2 : 2^j=2^k*2^(j-k) := by rw [←pow_add]; congr 1; omega
  by_cases h : q≤p
  · have h3 : 3^p=3^q*3^(p-q) := by rw [←pow_add]; congr 1; omega
    have ht := ((apart70 ⟨j-k,by omega⟩ ⟨p-q,by omega⟩).sym).scale (2^k*3^q)
    change Apart (2^k*3^q*3^(p-q)) (2^k*3^q*2^(j-k)) at ht
    rw [h2,h3]
    convert ht using 1 <;> ring
  · have h3' : 3^q=3^p*3^(q-p) := by rw [←pow_add]; congr 1; omega
    have hg : 3 ≤ 3^(q-p) := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤q-p by omega)
    have ha : 2 ≤ 2^(j-k)*3^(q-p) := by
      nlinarith only [hg, Nat.mul_le_mul_right (3^(q-p)) (Nat.one_le_two_pow (n:=j-k))]
    apply Or.inr; apply Or.inl
    rw [h2,h3']
    nlinarith only [Nat.mul_le_mul_left (1000*(2^k*3^p)) ha, Nat.zero_le (2^k*3^p)]

theorem no_middle_witness_70 {n m j k : ℕ} (hn : 2^70≤n) (hm : m≤n)
    (lower : 2^26 ≤ n-m) (upper : 100*(n-m)≤n) (hj : j≤70) (hk : k≤70)
    (high : n≤state j n) : state j n ≠ state k m := by
  intro hit
  have ⟨h1,h2⟩ := source_band hm hj hk (by decide : 26≤70)
    (by decide : 3^(70-26)≤2^70) (show 2*2^26≤n by omega) hit high
  let U := 2^k*3^(grade j n)
  let V := 2^j*3^(grade k m)
  change U*n < V*(m+2^26) at h1
  change V*m < U*(n+2^26) at h2
  have hp := (path_bound j n).1
  have hq := (path_bound k m).1
  have hsep : Apart U V := by
    by_cases h : k≤j
    · exact slope70_ordered h hj (by omega) (by omega)
    · exact (slope70_ordered (show j≤k by omega) hk (by omega) (by omega)).sym
  have hsv : U<V := by
    by_contra h
    have hb := Nat.mul_le_mul_left V (show m+2^26≤n by omega)
    have hc := Nat.mul_le_mul_right n (show V≤U by omega)
    omega
  have hg : 1011*U≤1000*V := by rcases hsep with h|h|h <;> omega
  have hlast : 1011*m < 1000*(n+2^26) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=U)
    nlinarith only [Nat.mul_le_mul_right m hg, Nat.mul_lt_mul_of_pos_left h2 (by decide : 0<1000)]
  omega

end CollatzEarlyIntersections
