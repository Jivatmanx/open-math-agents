import CollatzExactDepth

/-! A finite, integer-only decision for equal-clock, equal-grade meetings
with a catalogue of convergent paths. No hit is assumed for the target. -/
namespace CollatzBalancedDeadline
open CollatzStrongInduction CollatzExactDepth CollatzLatePowers

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000

def score (A x t : ℕ) : ℤ := (A:ℤ)+2*(oddCount t x:ℤ)-(t:ℤ)

def Balanced (k j x y : ℕ) := ∃ t, landing t x=landing t y ∧
    2*k+oddCount t x=2*j+oddCount t y

def Cross (A C t x : ℕ) := C+t+(landing t x).log2<A+2*oddCount t x

def bound (A C L : ℕ) := L+7*(C+L-A)

private theorem root_profile (t : ℕ) :
    landing t 1=1+t%2 ∧ 2*oddCount t 1=t+t%2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨v,p⟩ := clocks t 1 1
    rw [ih.1] at v p
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · rw [h] at v p
      change landing (t+1) 1=2 at v
      change oddCount (t+1) 1=oddCount t 1+1 at p
      omega
    · rw [h] at v p
      change landing (t+1) 1=1 at v
      change oddCount (t+1) 1=oddCount t 1+0 at p
      omega

theorem good_first {x : ℕ} (g : Good x) : ∃ h, FirstHit x h := by
  obtain ⟨a,b,meet⟩ := (eventual_meeting_iff good_one).mp g
  have existsHit : ∃ t, landing t x=1 := by
    rw [(root_profile b).1] at meet
    rcases Nat.mod_two_eq_zero_or_one b with z|o
    · exact ⟨a,by simpa [z] using meet⟩
    · have at2 : landing a x=2 := by simpa [o] using meet
      refine ⟨a+1,?_⟩
      rw [(clocks a 1 x).1,at2]; rfl
  classical
  exact ⟨Nat.find existsHit,Nat.find_spec existsHit,fun i h => Nat.find_min existsHit h⟩

private theorem after_root (A x h t : ℕ) (at1 : landing h x=1) (le : h≤t) :
    landing t x=1+(t-h)%2 ∧ score A x t=score A x h+((t-h)%2:ℕ) := by
  let d := t-h
  obtain ⟨v,p⟩ := clocks h d x
  rw [show h+d=t by dsimp only [d]; omega,at1] at v p
  have r := root_profile d
  refine ⟨v.trans r.1,?_⟩
  dsimp only [score]; dsimp only [d] at *
  omega

theorem return_score {A x u v : ℕ} (hu : landing u x=1) (hv : landing v x=1) :
    score A x u=score A x v := by
  rcases le_total u v with le|le
  · obtain ⟨a,b⟩ := after_root A x u v hu le
    rw [hv] at a; omega
  · obtain ⟨a,b⟩ := after_root A x v u hv le
    rw [hu] at a; omega

theorem balanced_hits (k j x y u v : ℕ) (hx : landing u x=1) (hy : landing v y=1) :
    Balanced k j x y ↔ score (4*k) x u=score (4*j) y v := by
  constructor
  · rintro ⟨t,meet,grade⟩
    let n := t+(u+v)
    have xx := clocks t (u+v) x
    have yy := clocks t (u+v) y
    rw [meet] at xx
    have ends : landing n x=landing n y := xx.1.trans yy.1.symm
    have count : 2*k+oddCount n x=2*j+oddCount n y := by
      dsimp only [n]; rw [xx.2,yy.2]; omega
    have eq : score (4*k) x n=score (4*j) y n := by dsimp only [score]; omega
    have h1 := after_root (4*k) x u n hx (by dsimp only [n]; omega)
    have h2 := after_root (4*j) y v n hy (by dsimp only [n]; omega)
    omega
  · intro eq
    let n := max u v
    have h1 := after_root (4*k) x u n hx (le_max_left _ _)
    have h2 := after_root (4*j) y v n hy (le_max_right _ _)
    have hpar : (n-u)%2=(n-v)%2 := by
      dsimp only [score] at eq
      dsimp only [n]; omega
    refine ⟨n,by omega,?_⟩
    dsimp only [score] at h1 h2 eq
    omega

theorem balanced_iff_first (k j x y v : ℕ) (hy : landing v y=1) :
    Balanced k j x y ↔ ∃ u, FirstHit x u ∧ score (4*k) x u=score (4*j) y v := by
  constructor
  · rintro ⟨t,meet,count⟩
    have gy := (landing_good v y).mpr (hy.symm ▸ good_one)
    obtain ⟨u,fu⟩ := good_first (any_meeting gy meet)
    exact ⟨u,fu,(balanced_hits k j x y u v fu.1 hy).mp ⟨t,meet,count⟩⟩
  · rintro ⟨u,fu,s⟩
    exact (balanced_hits k j x y u v fu.1 hy).mpr s

private theorem quarter_step (x : ℕ) (away : x≠1) :
    16*(shortcut x)^4≤2^(7*(x%2))*x^4 := by
  rcases Nat.mod_two_eq_zero_or_one x with ev|od
  · have step : 2*shortcut x=x := by rw [shortcut,if_pos ev]; omega
    have fourth := congrArg (fun m : ℕ => m^4) step
    change (2*shortcut x)^4=x^4 at fourth
    rw [mul_pow] at fourth
    rw [ev]; norm_num at fourth ⊢; omega
  · have step : 2*shortcut x=3*x+1 := by rw [shortcut,if_neg (by omega)]; omega
    have cmp : 3*shortcut x≤5*x := by omega
    have pow := Nat.pow_le_pow_left cmp 4
    rw [mul_pow,mul_pow] at pow
    rw [od]; norm_num at pow ⊢; omega

/-- Throughout any prefix before the first 1, each odd departure costs
at least one quarter-bit in the potential. This version uses only naturals. -/
theorem quarter_growth (t x : ℕ) (pos : 0<x) (away : ∀ i<t, landing i x≠1) :
    2^(4*t)*(landing t x)^4 ≤ 2^(7*oddCount t x)*x^4 := by
  induction t generalizing x with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let y := shortcut x
    let p := oddCount t y
    have tail := ih y (CollatzLateBase.step_pos pos) (fun i h => away (i+1) (by omega))
    have one := quarter_step x (away 0 (by omega))
    change 2^(4*t)*(landing t y)^4≤2^(7*p)*y^4 at tail
    change 16*y^4≤2^(7*(x%2))*x^4 at one
    change 2^(4*(t+1))*(landing t y)^4≤2^(7*(x%2+p))*x^4
    rw [show 4*(t+1)=4+4*t by ring,pow_add 2 4,
      show 7*(x%2+p)=7*p+7*(x%2) by ring,pow_add 2 (7*p)]
    calc
      _ = 16*(2^(4*t)*(landing t y)^4) := by ring
      _ ≤ 16*(2^(7*p)*y^4) := Nat.mul_le_mul_left _ tail
      _ = 2^(7*p)*(16*y^4) := by ring
      _ ≤ 2^(7*p)*(2^(7*(x%2))*x^4) := Nat.mul_le_mul_left _ one
      _ = _ := by ring

private theorem pow_four (a : ℕ) : ((2:ℕ)^a)^4=2^(4*a) := by rw [←pow_mul,Nat.mul_comm a 4]

private theorem bits (t x L : ℕ) (px : 0<x) (sz : x≤2^L) (away : ∀ i<t, landing i x≠1) :
    4*(t+(landing t x).log2)≤7*oddCount t x+4*L := by
  let y := landing t x
  let p := oddCount t x
  have yl := Nat.log2_self_le (CollatzLateBase.land_pos t px).ne'
  have cmp : 2^(4*(t+y.log2))≤(2:ℕ)^(7*p+4*L) := calc
    _ = 2^(4*t)*(2^y.log2)^4 := by rw [Nat.mul_add,pow_add,pow_four]
    _ ≤ 2^(4*t)*y^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left yl 4)
    _ ≤ 2^(7*p)*x^4 := quarter_growth t x px away
    _ ≤ 2^(7*p)*(2^L)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sz 4)
    _ = _ := by rw [pow_four,pow_add]
  by_contra! bad
  exact (not_lt_of_ge cmp) (Nat.pow_lt_pow_right (by decide) bad)

theorem cross_by_deadline (A C L x t : ℕ) (pos : 0<x) (sz : x≤2^L)
    (late : bound A C L≤t) (miss : ∀ i≤t, landing i x≠1) : Cross A C t x := by
  have q := bits t x L pos sz (fun i h => miss i h.le)
  have p := CollatzLateBase.land_pos t pos
  have off := miss t (le_refl _)
  have lg : 1≤(landing t x).log2 := (Nat.le_log2 p.ne').mpr (by omega)
  dsimp only [bound] at late
  dsimp only [Cross]
  omega

theorem low_score_deadline (A C L x h : ℕ) (pos : 0<x) (sz : x≤2^L)
    (first : FirstHit x h) (small : score A x h≤(C:ℤ)) : h≤bound A C L := by
  have q := bits h x L pos sz first.2
  rw [first.1] at q
  dsimp only [score] at small
  dsimp only [bound]
  omega

private theorem floor_growth (t y : ℕ) (positive : 0<landing t y) :
    t+(landing t y).log2≤2*oddCount t y+y.log2 := by
  let p := oddCount t y
  let z := landing t y
  have pg : 2^(t+z.log2)≤4^p*y := calc
    _ = 2^t*2^z.log2 := pow_add _ _ _
    _ ≤ 2^t*z := Nat.mul_le_mul_left _ (Nat.log2_self_le positive.ne')
    _ ≤ _ := path_growth t y
  have cmp : (4:ℕ)^p*y<2^(2*p+y.log2+1) := by
    rw [show 2*p+y.log2+1=2*p+(y.log2+1) by omega,pow_add 2 (2*p),pow_mul]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)
  by_contra! bad
  have contra := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show 2*p+y.log2+1≤t+z.log2 by dsimp only [p,z]; omega)
  dsimp only [p,z] at cmp contra pg
  omega

theorem cross_persists (A C t d x : ℕ) (px : 0<x) (cross : Cross A C t x) :
    Cross A C (t+d) x := by
  have gr := floor_growth d (landing t x)
    (CollatzLateBase.land_pos d (CollatzLateBase.land_pos t px))
  obtain ⟨v,p⟩ := clocks t d x
  dsimp only [Cross] at cross ⊢
  rw [v,p]
  omega

/-- A crossing excludes low scores at every hit, past or future. -/
theorem cross_excludes (A C t x u : ℕ) (cross : Cross A C t x) (hit : landing u x=1) :
    (C:ℤ)<score A x u := by
  let w := u+2*t
  have r := after_root A x u w hit (by dsimp only [w]; omega)
  have par : (w-u)%2=0 := by dsimp only [w]; omega
  rw [par] at r
  have endp : landing w x=1 := r.1
  let d := w-t
  have clocks' := clocks t d x
  rw [show t+d=w by dsimp only [d,w]; omega] at clocks'
  have atroot := clocks'.1.symm.trans endp
  have small := floor_growth d (landing t x) (by rw [atroot]; decide)
  rw [atroot] at small
  dsimp only [Cross] at cross
  dsimp only [score] at r ⊢
  dsimp only [d,w] at *
  omega

/-- A bounded finite search decides every balanced match against the entire
earlier catalogue. The RHS places no unproved hitting assumption on x. -/
theorem bounded_catalogue (k x C L : ℕ) (paths clocks' : ℕ → ℕ)
    (px : 0<x) (sz : x≤2^L)
    (known : ∀ j, 1≤j → j<k → landing (clocks' j) (paths j)=1)
    (caps : ∀ j, 1≤j → j<k → score (4*j) (paths j) (clocks' j)≤(C:ℤ)) :
    (∃ j, 1≤j ∧ j<k ∧ Balanced k j x (paths j)) ↔
    ∃ u≤bound (4*k) C L, FirstHit x u ∧ ∃ j, 1≤j ∧ j<k ∧
      score (4*k) x u=score (4*j) (paths j) (clocks' j) := by
  constructor
  · rintro ⟨j,pj,bj,ok⟩
    obtain ⟨u,first,eq⟩ := (balanced_iff_first k j x _ _ (known j pj bj)).mp ok
    exact ⟨u,low_score_deadline _ _ _ _ _ px sz first (eq ▸ caps j pj bj),first,j,pj,bj,eq⟩
  · rintro ⟨u,_,first,j,pj,bj,eq⟩
    exact ⟨j,pj,bj,(balanced_iff_first k j x _ _ (known j pj bj)).mpr ⟨u,first,eq⟩⟩

/-- A Boolean decision on genuinely finite types. The accompanying integer
replay implements this bounded search in a single pass over the target. -/
def answer (k x C L : ℕ) (paths dates : ℕ → ℕ) : Bool :=
  decide (∃ u : Fin (bound (4*k) C L+1), landing u.val x=1 ∧
    ∃ j : Fin k, 1≤j.val ∧ score (4*k) x u.val=score (4*j.val) (paths j.val) (dates j.val))

theorem answer_correct (k x C L : ℕ) (paths dates : ℕ → ℕ)
    (px : 0<x) (sz : x≤2^L)
    (known : ∀ j, 1≤j → j<k → landing (dates j) (paths j)=1)
    (caps : ∀ j, 1≤j → j<k → score (4*j) (paths j) (dates j)≤(C:ℤ)) :
    answer k x C L paths dates=true ↔ ∃ j, 1≤j ∧ j<k ∧ Balanced k j x (paths j) := by
  unfold answer
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u,at1,j,pos,eq⟩
    exact ⟨j.val,pos,j.isLt,(balanced_hits k j.val x _ u.val _ at1 (known j.val pos j.isLt)).mpr eq⟩
  · intro ok
    obtain ⟨u,le,f,j,pj,bj,eq⟩ := (bounded_catalogue k x C L paths dates px sz known caps).mp ok
    exact ⟨⟨u,by omega⟩,f.1,⟨j,bj⟩,pj,eq⟩

/-- The requested eight-step-margin deadline already excludes every
comparison, with no restriction on either earlier path's duration. -/
theorem miss_proposed_deadline (k x C L : ℕ) (paths dates : ℕ → ℕ)
    (px : 0<x) (sz : x≤2^L)
    (known : ∀ j, 1≤j → j<k → landing (dates j) (paths j)=1)
    (caps : ∀ j, 1≤j → j<k → score (4*j) (paths j) (dates j)≤(C:ℤ)) :
    let B := L+8*(1+(C+L-4*k))
    (∀ i≤B, landing i x≠1) →
      Cross (4*k) C B x ∧ ¬∃ j, 1≤j ∧ j<k ∧ Balanced k j x (paths j) := by
  intro B miss
  have crossed := cross_by_deadline (4*k) C L x B px sz (by dsimp only [bound,B]; omega) miss
  refine ⟨crossed,?_⟩
  rintro ⟨j,pj,bj,ok⟩
  obtain ⟨u,f,eq⟩ := (balanced_iff_first k j x _ _ (known j pj bj)).mp ok
  have strict := cross_excludes (4*k) C B x u crossed f.1
  rw [eq] at strict
  exact (not_lt_of_ge (caps j pj bj)) strict

/-- At unequal clocks the difference of prefix scores is independent of the
chosen meeting. It is the difference of the two terminal scores. -/
theorem ordinary_gain (A D x y a b u v : ℕ) (meet : landing a x=landing b y)
    (hx : landing u x=1) (hy : landing v y=1) :
    score A x a-score D y b=score A x u-score D y v := by
  have gy := (landing_good v y).mpr (hy.symm ▸ good_one)
  obtain ⟨w,fw⟩ := good_first ((landing_good b y).mp gy)
  obtain ⟨xs,xp⟩ := clocks a w x
  obtain ⟨ys,yp⟩ := clocks b w y
  rw [meet] at xs xp
  have top := return_score (A:=A) hx (xs.trans fw.1)
  have low := return_score (A:=D) hy (ys.trans fw.1)
  dsimp only [score] at top low ⊢
  omega

/-- Any fixed allowance on the gain of an ordinary meeting can also be
decided before the target is certified. The two clocks are independent. -/
theorem bounded_ordinary_gain (A D x y v C L : ℕ) (allowance : ℤ)
    (px : 0<x) (sz : x≤2^L) (hy : landing v y=1)
    (ceiling : score D y v+allowance≤(C:ℤ)) :
    (∃ a b, landing a x=landing b y ∧ score A x a-score D y b≤allowance) ↔
    ∃ u≤bound A C L, FirstHit x u ∧ score A x u-score D y v≤allowance := by
  constructor
  · rintro ⟨a,b,meet,ok⟩
    have gy := (landing_good v y).mpr (hy.symm ▸ good_one)
    obtain ⟨u,fu⟩ := good_first (any_meeting gy meet)
    rw [ordinary_gain A D x y a b u v meet fu.1 hy] at ok
    exact ⟨u,low_score_deadline A C L x u px sz fu (by omega),fu,ok⟩
  · rintro ⟨u,_,fu,ok⟩
    exact ⟨u,v,fu.1.trans hy.symm,ok⟩

end CollatzBalancedDeadline
