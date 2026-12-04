import CollatzPowers

/-! Actual unequal-clock scores, the first nontrivial binary lift of the
27/9 seed, and a conditional positive-score meeting with the earlier power 9.
The finite census and the analytic bound on bounded gains are separate. -/
namespace CollatzPowerSurplus
open CollatzStrongInduction
set_option exponentiation.threshold 1024

def defect (k j a b : ℕ) : ℤ :=
  2*((k:ℤ)-j+(oddCount a (3^k):ℤ)-oddCount b (3^j))-((a:ℤ)-b)

def score (k t : ℕ) : ℤ := 2*((k:ℤ)+oddCount t (3^k))-t

private theorem clocks (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨v,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]; simp only [landing,oddCount,v,c,Nat.add_assoc]
    constructor <;> trivial

theorem common_tail {k j a b : ℕ} (same : landing a (3^k)=landing b (3^j)) (t : ℕ) :
    score k (a+t)-score j (b+t)=defect k j a b := by
  unfold score defect
  rw [(clocks a t _).2,(clocks b t _).2,same]
  omega

set_option maxRecDepth 8192 in
theorem small_changes :
    landing 64 27=20 ∧ landing 7 9=20 ∧ defect 3 2 64 7=15 ∧
    landing 1 81=122 ∧ landing 55 27=122 ∧ defect 4 3 1 55= -14 := by decide

set_option maxRecDepth 8192 in
theorem seed_initials : landing 64 27=20 ∧ oddCount 64 27=40 ∧
    landing 7 9=20 ∧ oddCount 7 9=5 := by decide

theorem seed_lifts (v u : ℕ) :
    landing 64 (27*(1+2^64*v))=20+3^43*v ∧
    landing 7 (9*(1+2^7*u))=20+3^7*u := by
  obtain ⟨a,b,c,d⟩ := seed_initials
  constructor
  · rw [show 27*(1+2^64*v)=27+2^64*(27*v) by ring,landing_cylinder,a,b]; ring
  · rw [show 9*(1+2^7*u)=9+2^7*(9*u) by ring,landing_cylinder,c,d]; ring

theorem seed_cannot_lift {l n v u : ℕ} (pn : 0<n)
    (above : 3^l=1+2^64*v) (below : 3^n=1+2^7*u) :
    landing 64 (3^(3+l))≠landing 7 (3^(2+n)) := by
  rw [pow_add,pow_add,above,below]
  change landing 64 (27*(1+2^64*v))≠landing 7 (9*(1+2^7*u))
  obtain ⟨left,right⟩ := seed_lifts v u
  rw [left,right]
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [hs,pow_succ] at below
  intro equal
  norm_num at equal below
  omega

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
theorem benchmark : landing 319 (3^1998)=landing 319 (3^1994) ∧
    oddCount 319 (3^1998)=166 ∧ oddCount 319 (3^1994)=170 ∧
    defect 1998 1994 319 319=0 := by decide

def earlierBase : ℕ := 4611686018427387906
def period : ℕ := 2^503
def lowResidue : ℕ :=
  9191472492002183895887261636101369779543070452052100496680124877747842316703585030994362261152957203279426068370361063957513592528209445470368851558409

private def powResidue (M : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%M
  | f+1,n =>
    let p := powResidue M f (n/2)
    (p*p*3^(n%2))%M

private theorem powResidue_spec (M f n : ℕ) (hn : n<2^f) :
    powResidue M f n=(3^n)%M := by
  induction f generalizing n with
  | zero =>
    have z : n=0 := by simpa using hn
    simp [z,powResidue]
  | succ f ih =>
    rw [pow_succ] at hn
    rw [powResidue,ih _ (by omega)]
    have e : 3^n=3^(n/2)*3^(n/2)*3^(n%2) := by
      calc
        3^n=3^((n/2+n/2)+n%2) := by congr 1; omega
        _ = _ := by rw [pow_add,pow_add]
    have hm : 3^(n/2)%M ≡ 3^(n/2) [MOD M] := by simp [Nat.ModEq]
    exact ((hm.mul hm).mul_right _).trans (by rw [e])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem base_residue : 3^earlierBase ≡ lowResidue [MOD 2^505] := by
  unfold Nat.ModEq
  rw [←powResidue_spec (2^505) 63 earlierBase (by decide)]; decide

private theorem order_multiple (n : ℕ) :
    ∃ u : ℕ, 3^(2^(n+1))=1+2^(n+3)*u := by
  induction n with
  | zero => exact ⟨1,by decide⟩
  | succ n ih =>
    obtain ⟨u,e⟩ := ih
    refine ⟨u+2^(n+2)*u^2,?_⟩
    rw [pow_succ 2 (n+1),pow_mul 3 (2^(n+1)) 2,e,
        show n+1+3=(n+3)+1 by omega,pow_succ 2 (n+3),pow_succ 2 (n+2)]
    ring

private theorem period_form (n : ℕ) : 3^(2^(n+1)) ≡ 1 [MOD 2^(n+3)] := by
  obtain ⟨u,e⟩ := order_multiple n
  rw [e]; simp [Nat.ModEq]

private theorem class_residue (n d t j r i : ℕ) (hd : d=2^(n+1)) (ht : t=n+3)
    (source : 3^j ≡ r [MOD 2^t]) : 3^(j+d*i) ≡ r [MOD 2^t] := by
  subst d; subst t
  rw [pow_add 3 j (2^(n+1)*i),pow_mul 3 (2^(n+1)) i]
  simpa using source.mul ((period_form n).pow i)

set_option maxRecDepth 8192 in
private theorem residue_paths :
    landing 505 (3*lowResidue)=landing 505 lowResidue ∧
    oddCount 505 (3*lowResidue)=254 ∧ oddCount 505 lowResidue=255 := by decide

set_option exponentiation.threshold 1024 in
theorem repair_505 (i : ℕ) :
    let j := earlierBase+period*i
    landing 505 (3^(j+1))=landing 505 (3^j) := by
  dsimp only
  let j := earlierBase+period*i
  have e : 3^j ≡ lowResidue [MOD 2^505] :=
    class_residue 502 period 505 earlierBase lowResidue i (by decide) (by decide) base_residue
  have small : lowResidue<2^505 := by decide
  change 3^j%2^505=lowResidue%2^505 at e
  rw [Nat.mod_eq_of_lt small] at e
  let v := 3^j/2^505
  have rep : lowResidue+2^505*v=3^j := by
    dsimp [v]; rw [←e]; exact Nat.mod_add_div _ _
  change landing 505 (3^(j+1))=landing 505 (3^j)
  obtain ⟨a,b,c⟩ := residue_paths
  rw [pow_succ,←rep,show (lowResidue+2^505*v)*3=3*lowResidue+2^505*(3*v) by ring,
      landing_cylinder,landing_cylinder,a,b,c]; ring

private theorem fifth_bound {k t p : ℕ} (hk : 0<k) (bound : 2^t≤4^p*3^k) :
    5*t<10*p+8*k := by
  have h5 := Nat.pow_le_pow_left bound 5
  have s : (3^5)^k < ((2^8:ℕ))^k := Nat.pow_lt_pow_left (by decide) hk.ne'
  have first : ((2:ℕ)^t)^5=2^(5*t) := by rw [←pow_mul]; congr 1; omega
  have last : (4^p*3^k)^5 = 2^(10*p)*(3^5)^k := by
    rw [mul_pow,←pow_mul,←pow_mul,show p*5=5*p by omega,pow_mul 4 5 p,
      show (4:ℕ)^5=2^10 by decide,←pow_mul,show k*5=5*k by omega,pow_mul 3 5 k]
  rw [first,last] at h5
  have e : 2^(5*t)<2^(10*p+8*k) := by
    rw [pow_add 2,pow_mul 2 8 k]
    exact h5.trans_lt (Nat.mul_lt_mul_of_pos_left s (by positivity))
  by_contra! h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)) e

theorem gain_at_eight {k a : ℕ} (hk : 0<k) (hit : landing a (3^k)=8) :
    2*(k:ℤ)-15 < 5*defect k 2 a 10 := by
  have bound := path_growth a (3^k)
  rw [hit,show (8:ℕ)=2^3 by decide,←pow_add] at bound
  have ex := fifth_bound hk bound
  unfold defect
  rw [show oddCount 10 (3^2)=6 by decide]
  omega

theorem root_lower_bound {k t : ℕ} (hk : 0<k) (hit : landing t (3^k)=1) :
    2*(k:ℤ)<5*score k t := by
  have bound := path_growth t (3^k)
  rw [hit,Nat.mul_one] at bound
  have ex := fifth_bound hk bound
  unfold score
  omega

private theorem start_bound (t x : ℕ) : x≤2^t*landing t x := by
  rw [CollatzPowers.affine]
  have h := Nat.mul_le_mul_right x (Nat.one_le_pow (oddCount t x) 3 (by decide))
  simp only [Nat.one_mul] at h; omega

private theorem before_eight {x r : ℕ} (first : landing r x=1 ∧ ∀ t<r, landing t x≠1)
    (hr : 3≤r) : landing (r-3) x=8 := by
  let a := r-3
  have eq : r=a+3 := by dsimp [a]; omega
  have hit := first.1
  rw [eq,(clocks a 3 x).1] at hit
  let y := landing a x
  change shortcut (shortcut (shortcut y))=1 at hit
  have pre1 (z : ℕ) (h : shortcut z=1) : z=2 := by unfold shortcut at h; split_ifs at h <;> omega
  have pre2 (z : ℕ) (h : shortcut z=2) : z=1 ∨ z=4 := by unfold shortcut at h; split_ifs at h <;> omega
  have pre4 (z : ℕ) (h : shortcut z=4) : z=8 := by unfold shortcut at h; split_ifs at h <;> omega
  rcases pre2 _ (pre1 _ hit) with h|h
  · have no := first.2 (a+1) (by omega)
    rw [(clocks a 1 x).1] at no
    change shortcut y≠1 at no
    exact (no h).elim
  · exact pre4 _ h

set_option maxRecDepth 8192 in
theorem positive_induction_family (i r : ℕ)
    (first : landing r (3^(earlierBase+period*i))=1 ∧
      ∀ t<r, landing t (3^(earlierBase+period*i))≠1) :
    let k := earlierBase+period*i+1
    landing (r-3) (3^k)=landing 10 9 ∧ 0<defect k 2 (r-3) 10 := by
  let j := earlierBase+period*i
  have fj : landing r (3^j)=1 ∧ ∀ t<r, landing t (3^j)≠1 := first
  have bj : 508≤j := by dsimp [j,earlierBase]; omega
  have br : 508≤r := by
    have s := start_bound r (3^j); rw [fj.1, Nat.mul_one] at s
    have l : 2^508 ≤ (3:ℕ)^j :=
      (Nat.pow_le_pow_left (by decide : 2≤3) 508).trans (Nat.pow_le_pow_right (by decide) bj)
    by_contra bad
    have lt : 2^r<2^508 := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega)
    omega
  have cert : landing 505 (3^(j+1))=landing 505 (3^j) := repair_505 i
  have eq : r-3=505+(r-508) := by omega
  have hit8 : landing (r-3) (3^(j+1))=8 := by
    have old := before_eight fj (by omega)
    rw [eq,(clocks 505 (r-508) _).1] at old ⊢
    rw [cert]; exact old
  change landing (r-3) (3^(j+1))=landing 10 9 ∧ 0<defect (j+1) 2 (r-3) 10
  refine ⟨by rw [hit8]; decide,?_⟩
  have gain := gain_at_eight (k:=j+1) (by omega) hit8
  omega

private theorem root_laps (d : ℕ) :
    landing (2*d) 1=1 ∧ oddCount (2*d) 1=d := by
  induction d with
  | zero => decide
  | succ d ih =>
    obtain ⟨v,c⟩ := clocks (2*d) 2 1
    rw [ih.1] at v c
    rw [ih.2] at c
    rw [show 2*(d+1)=2*d+2 by omega,v,c]
    exact ⟨by decide,by rw [show oddCount 2 1=1 by decide]⟩

private theorem root_balance {d : ℕ} (ret : landing d 1=1) : 2*oddCount d 1=d := by
  let n := d/2
  obtain ⟨l,p⟩ := root_laps n
  rcases (show d=2*n ∨ d=2*n+1 by dsimp [n]; omega) with e|e
  · rw [e,p]
  · rw [e,(clocks (2*n) 1 1).1,l,show landing 1 1=2 by decide] at ret
    omega

theorem hit_score_unique {k a b : ℕ} (ha : landing a (3^k)=1) (hb : landing b (3^k)=1) :
    score k a=score k b := by
  have ordered {s t : ℕ} (hs : landing s (3^k)=1) (ht : landing t (3^k)=1) (le : s≤t) :
      score k s=score k t := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
    rw [e,(clocks s d _).1,hs] at ht
    have bal := root_balance ht
    unfold score
    rw [e,(clocks s d _).2,hs]
    omega
  rcases le_total a b with h|h
  · exact ordered ha hb h
  · exact (ordered hb ha h).symm

/-- Each clock is a certificate, verified by exact iteration below. -/
private def smallTimes : List ℕ := [0,5,13,70,16,62,24,51,51,32,89,89,89,89,97,135,
  89,127,97,70,70,173,276,70,173,257,219,173,173,257,257,257,
  303,303,303,303,303,303,303,303,303,303,333,333,303,333,333,490,
  333,333,333,490,333,490,333,333,333,490,490,490,490,490,485,485,
  485,485,528,528,528,528,528,528,528,528,612,528,612,528,528,528,
  528,837,837,837,837,837,780,780,837,837,837,837,837,837,837,837,
  818,837,837,818,837,837,818,818,818,818,818,818,818,837,940,818,
  940,940,940,940,837,818,837,818,818,818,818,940,940,940,940,902,
  902,940,1143,902,902,902,902,902,1143,902,1116,1143,1143,1116,1116,1143,
  1116,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,
  1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1143,1154,1143,
  1143,1143,1154,1154,1154,1154,1143,1143,1143,1143,1154,1143,1143,1154,1154,1154,
  1154,1704,1154,1154,1552,1552,1552,1704,1154,1704,1154,1704,1552,1704,1704,1704,
  1704,1704,1704,1704,1704,1704,1704,1704,1720,1704,1720,1720,1720,1720,1720,1704,
  1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,
  1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704,1704]

private def row (k : ℕ) : Bool :=
  let t := smallTimes[k]?.getD 0
  decide (landing t (3^k)=1 ∧
    (score k t≤102 → k≤56 ∧ score k t≤87))

private def checkedTo : ℕ → Bool
  | 0 => row 0
  | n+1 => checkedTo n && row (n+1)

private theorem extract_row (n k : ℕ) (range : k≤n) (allDone : checkedTo n=true) :
    row k=true := by
  induction n with
  | zero =>
    have zero : k=0 := by omega
    subst k
    exact allDone
  | succ n ih =>
    obtain ⟨rest,last⟩ := Bool.and_eq_true_iff.mp allDone
    by_cases small : k≤n
    · exact ih small rest
    · have e : k=n+1 := by omega
      rwa [e]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private theorem table_checked : checkedTo 254=true := by decide

private theorem finite_barrier {k t : ℕ} (hit : landing t (3^k)=1) (small : score k t≤102) :
    k≤56 ∧ score k t≤87 := by
  have range : k≤254 := by
    by_contra! h
    have := root_lower_bound (k:=k) (by omega) hit
    omega
  have r := extract_row 254 k range table_checked
  unfold row at r
  have h := of_decide_eq_true r
  obtain ⟨root,rule⟩ := h
  have eq := hit_score_unique hit root
  rw [eq] at small ⊢
  exact rule small

inductive Reach15 : ℕ → Prop
  | base : Reach15 0
  | next {j k a b : ℕ} (prior : j<k) (previous : Reach15 j)
      (join : landing a (3^k)=landing b (3^j)) (cost : defect k j a b≤15) : Reach15 k

theorem cap_fifteen (k : ℕ) (chain : Reach15 k) :
    k≤56 ∧ ∃ t, landing t (3^k)=1 ∧ score k t≤87 := by
  induction chain with
  | base => exact ⟨by decide,0,by decide,by decide⟩
  | @next j k a b _ _ join cost ih =>
    obtain ⟨_,t,hit,low⟩ := ih
    let s := t+b
    have h : landing (b+s) (3^j)=1 := by
      rw [show b+s=t+2*b by dsimp [s]; omega,(clocks t (2*b) _).1,hit]
      exact (root_laps b).1
    have high : landing (a+s) (3^k)=1 := by
      rw [(clocks b s _).1] at h
      rw [(clocks a s _).1,join]; exact h
    have shift := common_tail join s
    have old := hit_score_unique hit h
    have bound : score k (a+s)≤102 := by omega
    obtain ⟨size,lim⟩ := finite_barrier high bound
    exact ⟨size,a+s,high,lim⟩

end CollatzPowerSurplus
