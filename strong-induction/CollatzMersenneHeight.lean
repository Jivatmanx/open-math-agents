import CollatzMersenneShadow
import CollatzExactDepth

/-! An unbounded height ratio for directed tripling proofs, independent
of the number of ordinary or licensed edges. -/
namespace CollatzMersenneHeight
open CollatzStrongInduction CollatzExactDepth

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

def Stays (K t x : ℕ) := ∀ i≤t, landing i x≤K

/-- Numerical reachability from 1 using precisely the licensed orientations.
The bound is imposed at every visited vertex. -/
inductive Route (q K : ℕ) : ℕ → Prop
  | one (small : 1≤K) : Route q K 1
  | forward {x} (path : Route q K x) (small : shortcut x≤K) : Route q K (shortcut x)
  | backward {x} (path : Route q K (shortcut x)) (small : x≤K) : Route q K x
  | triple {x} (path : Route q K x) (before : x<q) (eligible : x%6=1) (small : 3*x≤K) :
      Route q K (3*x)

private theorem one_more (t x : ℕ) : landing (t+1) x=shortcut (landing t x) := (clocks t 1 x).1

private theorem append_stay (K t x : ℕ) (old : Stays K t x) (new : landing (t+1) x≤K) :
    Stays K (t+1) x := by
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with lt|rfl
  · exact old i (by omega)
  · exact new

private theorem zero_stay {x K : ℕ} (h : x≤K) : Stays K 0 x := by
  intro i hi
  have e : i=0 := by omega
  rw [e]; exact h

private theorem small_source (q K n : ℕ) (positive : 1<3*q) (path : Route q K n) :
    ∃ y<3*q, ∃ a b, Stays K a n ∧ Stays K b y ∧ landing a n=landing b y := by
  induction path with
  | one small => exact ⟨1,positive,0,0,zero_stay small,zero_stay small,rfl⟩
  | @triple x _ before _ small _ =>
    exact ⟨3*x,by omega,0,0,zero_stay small,zero_stay small,rfl⟩
  | @backward x _ small ih =>
    obtain ⟨y,yq,a,b,high,low,hit⟩ := ih
    refine ⟨y,yq,a+1,b,?_,low,hit⟩
    intro i le
    cases i with
    | zero => exact small
    | succ i => exact high i (by omega)
  | @forward x _ small ih =>
    obtain ⟨y,yq,a,b,high,low,hit⟩ := ih
    cases a with
    | zero =>
      change x=landing b y at hit
      have e : shortcut x=landing (b+1) y := by rw [one_more,←hit]
      exact ⟨y,yq,0,b+1,zero_stay small,append_stay _ _ _ low (e ▸ small),e⟩
    | succ a =>
      exact ⟨y,yq,a,b,fun i le => high (i+1) (by omega),low,hit⟩

private theorem odd_le (t n : ℕ) : oddCount t n≤t := by
  induction t generalizing n with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; have := ih (shortcut n); omega

private theorem sides (t y : ℕ) :
    3^(oddCount t y)*(y+1)≤2^t*(landing t y+1) ∧
    2^t*(landing t y+1)≤3^(oddCount t y)*(y+2^(t-oddCount t y)) := by
  induction t generalizing y with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let z := shortcut y
    let p := oddCount t z
    obtain ⟨lo,hi⟩ := ih z
    change 3^p*(z+1)≤2^t*(landing t z+1) at lo
    change 2^t*(landing t z+1)≤3^p*(z+2^(t-p)) at hi
    have pt : p≤t := odd_le t z
    change 3^(y%2+p)*(y+1)≤2^(t+1)*(landing t z+1) ∧
      2^(t+1)*(landing t z+1)≤3^(y%2+p)*(y+2^(t+1-(y%2+p)))
    by_cases even : y%2=0
    · have eq : 2*z=y := by dsimp [z,shortcut]; rw [if_pos even]; omega
      rw [even,Nat.zero_add,show t+1-p=(t-p)+1 by omega,pow_succ 2 t,pow_succ 2 (t-p)]
      constructor <;> nlinarith only [lo,hi,congrArg (fun a : ℕ => 3^p*a) eq,Nat.zero_le (3^p)]
    · have odd : y%2=1 := by omega
      have eq : 2*z=3*y+1 := by dsimp [z,shortcut]; rw [if_neg even]; omega
      rw [odd,show 1+p=p+1 by omega,pow_succ 3 p,pow_succ 2 t,show t+1-(p+1)=t-p by omega]
      have spare := Nat.mul_le_mul_left (3^p) (Nat.one_le_two_pow (n:=t-p))
      constructor <;> nlinarith only [lo,hi,congrArg (fun a : ℕ => 3^p*a) eq,spare]

/-- After reversing a moves from the peak, X=A*D+c with A integral and
3A ≤ c < 4A. This uses both sides of the affine coordinate bound. -/
private theorem translated (a X D : ℕ) (reach : 2^a*(landing a X+1)=3^a*(D+4)) :
    ∃ A c : ℕ, 0<A ∧ 3*A≤c ∧ c<4*A ∧ X=A*D+c := by
  let p := oddCount a X
  let A := 3^(a-p)
  have pl : p≤a := odd_le _ _
  have split : 3^a=3^p*A := by dsimp only [A]; rw [←pow_add,show p+(a-p)=a by omega]
  obtain ⟨l,r⟩ := sides a X
  change 3^p*(X+1)≤_ at l
  change _≤3^p*(X+2^(a-p)) at r
  rw [reach,split,Nat.mul_assoc] at l r
  have pp : 0<3^p := by positivity
  have left := Nat.le_of_mul_le_mul_left l pp
  have right := Nat.le_of_mul_le_mul_left r pp
  have fac : 2^(a-p)≤A := Nat.pow_le_pow_left (by decide) _
  have ap : 0<A := by dsimp [A]; positivity
  rw [Nat.mul_add] at left right
  let c := X-A*D
  exact ⟨A,c,ap,by dsimp [c]; omega,by dsimp [c]; omega,by dsimp [c]; omega⟩

/-- The cleared-denominator height argument. At a vertex (3^k*f)*Z+c,
k is the number of odd inverse moves still to undo. The invariant is
B*c < 4*k*(3^k*f). Each odd inverse decreases k while keeping c positive. -/
private theorem drain (t y Z B K k f c : ℕ) (zp : 0<Z) (box : 8*K≤B*Z)
    (stays : Stays K t y) (enough : k≤oddCount t y) (pos : 0<c)
    (value : landing t y=(3^k*f)*Z+c) (budget : B*c<4*k*(3^k*f)) : False := by
  induction t generalizing k f c with
  | zero =>
    change k≤0 at enough
    have zero : k=0 := by omega
    simp [zero] at budget
  | succ t ih =>
    cases k with
    | zero => simp at budget
    | succ k =>
      let x := landing t y
      let U := 3^k*f
      have pw : 3^(k+1)*f=3*U := by dsimp [U]; rw [pow_succ]; ring
      rw [pw] at value budget
      have bound := stays (t+1) (le_refl _)
      have step := one_more t y
      change landing (t+1) y=shortcut x at step
      rw [value] at bound
      have cap : 24*U≤B := by
        have scaled : (24*U)*Z≤B*Z := by nlinarith only [bound,box,Nat.zero_le c]
        exact Nat.le_of_mul_le_mul_right scaled zp
      rw [step] at value
      have oc := (clocks t 1 y).2
      change oddCount (t+1) y=oddCount t y+(x%2+0) at oc
      rw [oc] at enough
      have remaining : Stays K t y := fun i le => stays i (by omega)
      by_cases even : x%2=0
      · have prev : x=2*(3*U*Z+c) := by rw [shortcut,if_pos even] at value; omega
        apply ih (k+1) (2*f) (2*c) remaining (by omega) (by omega)
        · change x=_
          rw [prev,pow_succ]; dsimp only [U]; ring
        · rw [pow_succ]; dsimp only [U] at budget
          nlinarith only [budget]
      · have odd : x%2=1 := by omega
        have prev : 3*x+1=2*(3*U*Z+c) := by rw [shortcut,if_neg even] at value; omega
        have xp : 2*U*Z<x := by nlinarith only [prev,pos]
        let d := x-2*U*Z
        have next : x=2*U*Z+d := by dsimp [d]; omega
        have residue : 3*d+1=2*c := by nlinarith only [prev,next]
        apply ih k (2*f) d remaining (by omega) (by dsimp [d]; omega)
        · change x=_; rw [next]; dsimp only [U]; ring
        · have prod := congrArg (fun t : ℕ => B*t) residue
          dsimp only [U] at budget cap
          nlinarith only [prod,budget,cap]

private theorem end_rise (e a : ℕ) (aLe : a≤e) :
    2^a*(landing a (2^e-1)+1)=3^a*2^e := by
  have rep : 2^a*2^(e-a)=2^e := by rw [←pow_add,show a+(e-a)=e by omega]
  have endp := (CollatzMersenneShadow.climb a (2^(e-a)) (by positivity)).1
  rw [rep] at endp
  have pp : 0<3^a*2^(e-a) := by positivity
  rw [endp,show 3^a*2^(e-a)-1+1=3^a*2^(e-a) by omega]
  calc
    _ = 3^a*(2^a*2^(e-a)) := by ring
    _ = _ := by rw [rep]

private theorem ternary_digits (H : ℕ) : ∃ v : ℕ, 4^(3^H)=1+3^(H+1)*v := by
  induction H with
  | zero => exact ⟨1,by decide⟩
  | succ H ih =>
    obtain ⟨v,eq⟩ := ih
    refine ⟨v+3^(H+1)*v^2+3^(2*H+1)*v^3,?_⟩
    rw [pow_succ 3 H,pow_mul 4 (3^H) 3,eq,pow_succ 3 (H+1),
      show 2*H+1=H+H+1 by omega,pow_succ 3 (H+H),pow_add 3 H H,pow_succ 3 H]
    ring

/-- A slightly stronger bound than H*(M-3)/8, for routes of any length. -/
theorem height_obstruction (H K : ℕ) (positive : 1≤H) :
    let e := 2+2*3^H
    let M := 2^e-1
    8*K≤(H+1)*(M-3) → ¬Route (M/3) K M := by
  intro e M box route
  have powP : 0<3^H := by positivity
  have e4 : 4≤e := by dsimp only [e]; omega
  have size := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) e4
  obtain ⟨v,seed⟩ := ternary_digits H
  have form : 2^e=4*(1+3^(H+1)*v) := by
    dsimp only [e]; rw [pow_add,pow_mul]; change 4*(4^(3^H))=_; rw [seed]
  let J := H+1
  let Z := 4*v
  have split : 2^e=4+3^J*Z := by dsimp only [J,Z]; rw [form]; ring
  have zp : 0<Z := by
    by_contra! small
    have zero : Z=0 := by omega
    rw [zero,Nat.mul_zero] at split; omega
  have e3 : 3∣3^J := dvd_pow_self 3 (by dsimp [J]; omega)
  change 8*K≤J*((2^e-1)-3) at box
  have D : (2^e-1)-3=3^J*Z := by omega
  rw [D] at box
  have mul : 3*(M/3)=M := by
    obtain ⟨w,ew⟩ := e3
    change 3*((2^e-1)/3)=2^e-1
    have eq : 4+3*w*Z-1=3*(1+w*Z) := by
      rw [Nat.mul_assoc]; omega
    rw [split,ew,eq,Nat.mul_div_cancel_left _ (by decide : 0<3)]
  obtain ⟨y,small,a,b,inside,back,hit⟩ := small_source (M/3) K M (by rw [mul]; dsimp [M]; omega) route
  rw [mul] at small
  have rise (t : ℕ) : (t+2)*2^t≤2*3^t := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ 2 t,pow_succ 3 t]
      nlinarith only [ih,Nat.zero_le (t*2^t)]
  have hp' (h : ℕ) : h+1≤3^h := by
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ]; omega
  have hp := hp' H
  have je : J≤e+2 := by dsimp only [J,e]; omega
  have high : a<e := by
    by_contra! far
    have w := inside e far
    have ep := (CollatzMersenneShadow.climb e 1 (by decide)).1
    simp only [Nat.mul_one] at ep
    change landing e (2^e-1)≤K at w; rw [ep] at w
    have g := (Nat.mul_le_mul_right (2^e) je).trans (rise e)
    have bnd : 8*K≤J*2^e := box.trans (Nat.mul_le_mul_left _ (show 3^J*Z≤2^e by omega))
    have c : 2≤3^e := by
      have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤e by omega)
      omega
    omega
  have odds := CollatzMersenneShadow.counterfamily H a b y small high.le hit.symm
  let L := b-a
  have cnt := odd_le b y
  have time : b=L+a := by dsimp [L]; omega
  let X := landing L y
  have combined := clocks L a y
  rw [←time] at combined
  have ep : landing a X=landing a M := combined.1.symm.trans hit.symm
  have identity : 2^a*(landing a X+1)=3^a*((3^J*Z)+4) := by
    rw [ep,show 3^J*Z+4=2^e by omega]; exact end_rise e a high.le
  obtain ⟨A,c,ap,cp,cap,val⟩ := translated a X (3^J*Z) identity
  have oj := odd_le a X
  have counts : oddCount b y=oddCount L y+oddCount a X := combined.2
  have surplus : J≤oddCount L y := by dsimp only [J]; omega
  have st : Stays K L y := fun i h => back i (by omega)
  apply drain L y Z (J*3^J) K J A c zp (by simpa [Nat.mul_assoc] using box)
    st surplus (by omega)
  · change X=_
    rw [val]; ring
  · have v := Nat.mul_lt_mul_of_pos_left cap (by dsimp [J]; positivity : 0<J*3^J)
    nlinarith only [v]

/-- Every fixed linear cap fails at all sufficiently deep members. -/
theorem no_linear_height (C H : ℕ) (pos : 1≤H) (deep : 16*C≤H+1) :
    let e := 2+2*3^H
    let M := 2^e-1
    ¬Route (M/3) (C*M) M := by
  intro e M
  apply height_obstruction H (C*M) pos
  change 8*(C*M)≤(H+1)*(M-3)
  have big : 4≤e := by
    have p : 0<3^H := by positivity
    dsimp only [e]; omega
  have size := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
  have twice : M≤2*(M-3) := by dsimp only [M]; omega
  have first := Nat.mul_le_mul_left (8*C) twice
  have second := Nat.mul_le_mul_right (M-3) deep
  nlinarith only [first,second]

end CollatzMersenneHeight
