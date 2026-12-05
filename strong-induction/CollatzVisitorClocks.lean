import CollatzRunVisitors

/-! Shifted affine remainders for an arbitrary proper tripling. The integer
alternative implies L > p + log_3(3/2)*(e+1) whenever the meeting is unbalanced. -/
namespace CollatzVisitorClocks
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue
open CollatzRunVisitors CollatzBalancedDeadline

set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The additive remainder when the affine coordinate is x+1. -/
def rem : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,x => 3^(oddCount t (shortcut x))*(1-x%2)+2*rem t (shortcut x)

theorem shifted (t x : ℕ) : 2^t*(landing t x+1)=3^(oddCount t x)*(x+1)+rem t x := by
  induction t generalizing x with
  | zero => simp [landing,oddCount,rem]
  | succ t ih =>
    have one : 2*(shortcut x+1)=3^(x%2)*(x+1)+(1-x%2) := by
      rcases Nat.mod_two_eq_zero_or_one x with ev|od
      · rw [shortcut,if_pos ev,ev]; omega
      · rw [shortcut,if_neg (by omega),od]; omega
    rw [landing,oddCount,rem,pow_succ 2 t,pow_add]
    nlinarith only [congrArg (fun z : ℕ => 2*z) (ih (shortcut x)),
      congrArg (fun z : ℕ => 3^(oddCount t (shortcut x))*z) one]

theorem rem_bound (t x : ℕ) :
    rem t x+3^(oddCount t x)≤3^(oddCount t x)*2^(t-oddCount t x) := by
  induction t generalizing x with
  | zero => simp [rem,oddCount]
  | succ t ih =>
    let p := oddCount t (shortcut x)
    let v := rem t (shortcut x)
    have h : v+3^p≤3^p*2^(t-p) := ih _
    have le : p≤t := odds_le _ _
    change 3^p*(1-x%2)+2*v+3^(x%2+p)≤3^(x%2+p)*2^(t+1-(x%2+p))
    rcases Nat.mod_two_eq_zero_or_one x with ev|od
    · rw [ev,Nat.zero_add,show t+1-p=(t-p)+1 by omega,pow_succ 2 (t-p)]
      nlinarith only [h]
    · rw [od,show 1+p=p+1 by omega,pow_succ 3 p,show t+1-(p+1)=t-p by omega]
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]
      nlinarith only [h,Nat.zero_le v]

def remainder (L t x : ℕ) := 2^(L-t)*rem t x

theorem aligned_bound (L t x : ℕ) (fit : t≤L) :
    remainder L t x < 3^(oddCount t x)*2^(L-oddCount t x) := by
  let p := oddCount t x
  have pos : 0<3^p := by positivity
  have b := rem_bound t x
  change rem t x+3^p≤3^p*2^(t-p) at b
  have pt : p≤t := odds_le _ _
  calc
    _ < 2^(L-t)*(3^p*2^(t-p)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^p*(2^(L-t)*2^(t-p)) := by ring
    _ = _ := by rw [←pow_add,show L-t+(t-p)=L-p by omega]

private theorem rem_short (L t x : ℕ) (fit : t≤L) : remainder L t x<3^L := by
  let p := oddCount t x
  have pt : p≤t := odds_le _ _
  calc
    _ < 3^p*2^(L-p) := aligned_bound _ _ _ fit
    _ ≤ 3^p*3^(L-p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add,show p+(L-p)=L by omega]

private theorem unit_two (t : ℕ) : 2^t%3≠0 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases (show 2^t%3=1 ∨ 2^t%3=2 by omega) with h|h <;> rw [h] <;> decide

private theorem unit_product (t u : ℕ) (unit : u%3≠0) : (2^t*u)%3≠0 := by
  have tu := unit_two t
  rw [Nat.mul_mod]
  rcases (show 2^t%3=1 ∨ 2^t%3=2 by omega) with h|h <;> rw [h] <;>
    rcases (show u%3=1 ∨ u%3=2 by omega) with g|g <;> rw [g] <;> decide

private theorem padded (L t x : ℕ) (fit : t≤L) :
    2^L*(landing t x+1)=2^(L-t)*3^(oddCount t x)*(x+1)+remainder L t x := by
  have pow : 2^(L-t)*2^t=2^L := by rw [←pow_add,Nat.sub_add_cancel fit]
  calc
    _ = 2^(L-t)*(2^t*(landing t x+1)) := by rw [←Nat.mul_assoc,pow]
    _ = _ := by rw [shifted]; dsimp only [remainder]; ring

private theorem leading (L a s e r u m : ℕ) (ha : a≤L) (hs : s≤L) (up : 0<u)
    (unit : u%3≠0) :
    let x := 3^e-1
    let y := 3^r*u-1
    let p := oddCount a x
    let v := oddCount s y
    landing a x=landing s y → m≤e+p → m≤r+v →
    remainder L a x<3^m → remainder L s y<3^m →
      e+p=r+v ∧ 2^(L-a)=2^(L-s)*u := by
  intro x y p v hit mh ml hrem lrem
  have xp : 0<3^e := by positivity
  have yp : 0<3^r*u := by positivity
  have h := padded L a x ha
  have l := padded L s y hs
  rw [hit] at h
  have eq : 3^(e+p)*2^(L-a)+remainder L a x=3^(r+v)*(2^(L-s)*u)+remainder L s y := by
    change 2^L*(landing s y+1)=2^(L-a)*3^p*(x+1)+remainder L a x at h
    change 2^L*(landing s y+1)=2^(L-s)*3^v*(y+1)+remainder L s y at l
    rw [show x+1=3^e by dsimp only [x]; omega] at h
    rw [show y+1=3^r*u by dsimp only [y]; omega] at l
    rw [pow_add,pow_add]; nlinarith only [h,l]
  have dl : 3^m∣3^(e+p)*2^(L-a) := dvd_mul_of_dvd_left (pow_dvd_pow 3 mh) _
  have dr : 3^m∣3^(r+v)*(2^(L-s)*u) := dvd_mul_of_dvd_left (pow_dvd_pow 3 ml) _
  have mods := congrArg (fun z : ℕ => z%(3^m)) eq
  have tails : remainder L a x=remainder L s y := by
    simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd dl,Nat.mod_eq_zero_of_dvd dr,
      Nat.mod_eq_of_lt hrem,Nat.mod_eq_of_lt lrem,Nat.zero_add] using mods
  rw [tails] at eq
  have lead := Nat.add_right_cancel eq
  have ex := exact_exponent (unit_two (L-a)) (unit_product (L-s) u unit) lead
  rw [ex] at lead
  exact ⟨ex,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(r+v)) lead⟩

private theorem odd_growth (t x : ℕ) : 2^(oddCount t x)*(landing t x+1)≤3^(oddCount t x)*(x+1) := by
  induction t generalizing x with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let p := oddCount t (shortcut x)
    have tail : 2^p*(landing t (shortcut x)+1)≤3^p*(shortcut x+1) := ih _
    change 2^(x%2+p)*(landing t (shortcut x)+1)≤3^(x%2+p)*(x+1)
    rcases Nat.mod_two_eq_zero_or_one x with ev|od
    · have h : shortcut x+1≤x+1 := by rw [shortcut,if_pos ev]; omega
      rw [ev,Nat.zero_add]; exact tail.trans (Nat.mul_le_mul_left _ h)
    · have h : 2*(shortcut x+1)=3*(x+1) := by rw [shortcut,if_neg (by omega)]; omega
      rw [od,pow_add,pow_add]; nlinarith only [Nat.mul_le_mul_left 2 tail,
        congrArg (fun z : ℕ => 3^p*z) h]

theorem meet_size (a s e r u : ℕ) (up : 0<u) (proper : 2^r*u<2^e) :
    let x := 3^e-1
    let y := 3^r*u-1
    let p := oddCount a x
    let v := oddCount s y
    landing a x=landing s y → 2^(r+v)*3^(e+p)<2^(a+e)*3^(r+v) := by
  intro x y p v hit
  have xp : 0<3^e := by positivity
  have yp : 0<3^r*u := by positivity
  have high := shifted a x
  change 2^a*(landing a x+1)=3^p*(x+1)+rem a x at high
  rw [hit,show x+1=3^e by dsimp only [x]; omega] at high
  have top : 3^(e+p)≤2^a*(landing s y+1) := by rw [pow_add]; nlinarith only [high,Nat.zero_le (rem a x)]
  have low := odd_growth s y
  change 2^v*(landing s y+1)≤3^v*(y+1) at low
  rw [show y+1=3^r*u by dsimp only [y]; omega] at low
  have scaled := Nat.mul_le_mul top (le_refl (2^r*2^v))
  have target := Nat.mul_le_mul_left (2^r*2^a) low
  have strict := Nat.mul_lt_mul_of_pos_left proper (by positivity : 0<2^a*3^v*3^r)
  rw [pow_add 2 r,pow_add 2 a,pow_add 3 r]
  nlinarith only [scaled,target,strict]

private theorem clock_scale (a e p k L : ℕ) (le : a≤L)
    (sized : 2^k*3^(e+p)<2^(a+e)*3^k) (low : k<L) :
    3^(e+p+1)<2^(e+1)*3^L := by
  obtain ⟨w,rep⟩ := Nat.exists_eq_add_of_le (show k+1≤L by omega)
  have extend := Nat.mul_le_mul_right (3^k) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show a+e≤L+e by omega))
  have known := Nat.mul_lt_mul_of_pos_left (sized.trans_le extend) (by decide : 0<3)
  have mult := Nat.mul_le_mul_left (2^k*2^(e+1)*3^(k+1)) (Nat.pow_le_pow_left (by decide : 2≤3) w)
  have exp : 2^(L+e)=2^k*2^(e+1)*2^w := by
    rw [show L+e=(k+(e+1))+w by omega,pow_add 2 (k+(e+1)),pow_add 2 k]
  rw [exp] at known
  rw [rep,pow_add 3 (k+1),pow_succ 3 (e+p)]
  rw [pow_succ 3 k] at mult ⊢
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  nlinarith only [known,mult]

private theorem normal_form (k : ℕ) : 3^(2*k)-1=8*X k := by
  have h := (by decide : 9 ≡ 1 [MOD 8]).pow k
  change 9^k%8=1^k%8 at h; rw [one_pow] at h
  change 9^k%8=1 at h
  rw [pow_mul]; change 9^k-1=8*((9^k-1)/8)
  have sum := Nat.mod_add_div (9^k) 8
  rw [h] at sum
  let w := 9^k/8
  change 1+8*w=9^k at sum
  rw [←sum]; omega

private theorem normalized_match (K j a : ℕ) :
    let x := 3^(2*K)-1
    let y := 3^(2*j)-1
    landing a x=landing a y → 2*K+oddCount a x=2*j+oddCount a y →
    Balanced K j (X K) (X j) := by
  intro x y hit grade
  have h0 : landing 3 x=X K ∧ oddCount 3 x=0 := by
    dsimp only [x]; rw [normal_form]; exact halves 3 _
  have l0 : landing 3 y=X j ∧ oddCount 3 y=0 := by
    dsimp only [y]; rw [normal_form]; exact halves 3 _
  have h1 := clocks a 3 x
  have l1 := clocks a 3 y
  have h2 := clocks 3 a x
  have l2 := clocks 3 a y
  rw [hit] at h1
  rw [h0.1,h0.2,Nat.zero_add,Nat.add_comm 3 a] at h2
  rw [l0.1,l0.2,Nat.zero_add,Nat.add_comm 3 a] at l2
  exact ⟨a,by omega,by omega⟩

/-- For an actual initial odd run, if it stops before the visitor clock
then u is odd. If it is truncated, s is zero. -/
theorem dichotomy (K b a r s u : ℕ) (tag : b%6=1) (proper : 3*b+1<2^(2*K))
    (shape : 3*b+1=2^r*u) (maximal : s=0 ∨ u%2=1) :
    let e := 2*K
    let x := 3^e-1
    let L := max a s
    landing a x=landing (r+s) (3*b) →
    (∃ j, 1≤j ∧ j<K ∧ 3*b=2^(2*j)-1 ∧ a=s ∧ Balanced K j (X K) (X j)) ∨
    3^(e+oddCount a x+1)<2^(e+1)*3^L := by
  intro e x L hit
  let y := 3^r*u-1
  let p := oddCount a x
  let v := oddCount s y
  have up : 0<u := by
    by_contra! z
    rw [show u=0 by omega,Nat.mul_zero] at shape; omega
  have unit : u%3≠0 := by
    intro z
    have dvd : 3∣2^r*u := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _
    rw [←shape] at dvd; omega
  have form : 3*b=2^r*u-1 := by omega
  have run : landing r (3*b)=y := by rw [form]; exact (CollatzMersenneShadow.climb r u up).1
  rw [(clocks r s _).1,run] at hit
  have ha : a≤L := le_max_left _ _
  have hs : s≤L := le_max_right _ _
  have bound : 2^r*u<2^e := by rwa [←shape]
  by_cases m1 : L≤e+p
  · by_cases m2 : L≤r+v
    · obtain ⟨ex,co⟩ := leading L a s e r u L ha hs up unit hit m1 m2
        (rem_short L a x ha) (rem_short L s y hs)
      have same : a=s := by
        rcases lt_trichotomy a s with lt|eq|gt
        · have val : L=s := max_eq_right lt.le
          rw [val,Nat.sub_self,pow_zero,Nat.one_mul] at co
          have even : 2∣2^(s-a) := dvd_pow_self 2 (by omega)
          rw [co] at even; omega
        · exact eq
        · have val : L=a := max_eq_left gt.le
          rw [val,Nat.sub_self,pow_zero] at co
          have even : 2∣2^(a-s)*u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          rw [←co] at even; omega
      have val : L=a := max_eq_left same.ge
      rw [←same,val,Nat.sub_self,pow_zero,Nat.one_mul] at co
      have pure : 3*b+1=2^r := by rw [←co,Nat.mul_one] at shape; exact shape
      have small : r<e := by
        by_contra! bad
        have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
        omega
      have re : r%2=0 := by
        by_contra! odd
        have ri : r=2*(r/2)+1 := by omega
        have cm := (((by decide : 2^2 ≡ 1 [MOD 3]).pow (r/2)).mul_right 2)
        have mod3 : 2^r%3=2 := by
          conv_lhs => rw [ri,pow_succ,pow_mul]
          simpa only [Nat.ModEq,one_pow,one_mul] using cm
        omega
      have rp : 0<r := by
        by_contra! bad
        rw [show r=0 by omega,pow_zero] at pure; omega
      let j := r/2
      have ri : r=2*j := by dsimp only [j]; omega
      have yy : y=3^(2*j)-1 := by dsimp only [y]; rw [←co,Nat.mul_one,ri]
      change e+oddCount a x=r+oddCount s y at ex
      rw [←same,yy,ri] at ex
      rw [←same,yy] at hit
      exact Or.inl ⟨j,by omega,by dsimp only [e] at small; omega,by rw [←ri,←pure]; omega,same,
        normalized_match K j a hit ex⟩
    · exact Or.inr (clock_scale a e p (r+v) L ha (meet_size a s e r u up bound hit) (by omega))
  · right
    have cmp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show e+p+1≤L by omega)
    have two := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤e+1 by omega)
    have pos : 0<3^L := by positivity
    nlinarith only [cmp,Nat.mul_le_mul_right (3^L) two,pos]

/-- m is the exact binary valuation. This includes a visit before the
initial odd run is exhausted, with r=min(t,m) and s=t-r. -/
theorem actual_clocks (K b a t m w : ℕ) (tag : b%6=1) (proper : 3*b+1<2^(2*K))
    (shape : 3*b+1=2^m*w) (odd : w%2=1) :
    let r := min t m
    let s := t-r
    let x := 3^(2*K)-1
    landing a x=landing t (3*b) →
    (∃ j, 1≤j ∧ j<K ∧ 3*b=2^(2*j)-1 ∧ a=s ∧ Balanced K j (X K) (X j)) ∨
    3^(2*K+oddCount a x+1)<2^(2*K+1)*3^(max a s) := by
  intro r s x hit
  let u := 2^(m-r)*w
  have le : r≤m := min_le_right _ _
  have factor : 3*b+1=2^r*u := by
    dsimp only [u]; rw [←Nat.mul_assoc,←pow_add,show r+(m-r)=m by omega,←shape]
  have branches : s=0 ∨ u%2=1 := by
    by_cases h : t≤m
    · left; dsimp [s,r]; omega
    · right; dsimp only [u,r]; rw [min_eq_right (by omega : m≤t),Nat.sub_self,pow_zero,Nat.one_mul,odd]
  apply dichotomy K b a r s u tag proper factor branches
  change landing a x=landing (r+s) (3*b)
  rw [show r+s=t by dsimp [r,s]; omega]; exact hit

/-- An all-even suffix forces d<a. The last two inequalities give the
sharper lower bound on the number of even target departures. -/
theorem pure_even_clock (a e l d u : ℕ) (up : 0<u) (unit : u%3≠0)
    (proper : 2^l*u<2^e) :
    let x := 3^e-1
    let p := oddCount a x
    2^d*landing a x+1=3^l*u →
      d<a ∧ 3^l<3^p*2^(a-p) ∧ 2^l*3^(e+p)<2^(a+e)*3^l := by
  intro x p rep
  let z := landing a x
  let y := 3^l*u-1
  have bounds := finite_search e l d z u up rep proper
  have af := CollatzPowers.affine a x
  have positive : 0<3^e := by positivity
  have enough := Nat.mul_le_mul_right x (show 1≤3^p by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  change 2^a*z=3^p*x+CollatzPowers.offset a x at af
  have lower : 3^e-1≤2^a*z := by change x≤_; nlinarith only [enough,af,Nat.zero_le (CollatzPowers.offset a x)]
  have da : d<a := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad)
    omega
  have q0 : oddCount d y=0 ∧ landing d y=z := by
    have id : y=2^d*z := by dsimp only [y]; change 2^d*z+1=3^l*u at rep; omega
    rw [id]; exact ⟨(halves d z).2,(halves d z).1⟩
  have hit : landing a x=landing d y := q0.2.symm
  have grow := meet_size a d e l u up proper hit
  change 2^(l+oddCount d y)*3^(e+p)<2^(a+e)*3^(l+oddCount d y) at grow
  rw [q0.1,Nat.add_zero] at grow
  refine ⟨da,?_,grow⟩
  by_contra! cap
  have hi := aligned_bound a a x (le_refl _)
  have lo := aligned_bound a d y da.le
  rw [q0.1,pow_zero,Nat.one_mul,Nat.sub_zero] at lo
  have pa : p≤a := odds_le _ _
  have bridge : 2^a≤3^p*2^(a-p) := calc
    _ = 2^p*2^(a-p) := by rw [←pow_add,show p+(a-p)=a by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) p)
  have ex := (leading a a d e l u l (le_refl _) da.le up unit hit
    (by have := bounds.1; omega) (by omega) (hi.trans_le cap) (lo.trans_le (bridge.trans cap))).1
  change e+p=l+oddCount d y at ex
  rw [q0.1,Nat.add_zero] at ex
  omega

end CollatzVisitorClocks
