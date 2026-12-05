import CollatzPowers
import Mathlib.Tactic

/-! A ternary shadow of 3 along the initial Mersenne climb. For arbitrarily
large exponents in the test family, every smaller ordinary source of an
initial high state must use an unbounded surplus of odd departures. -/
namespace CollatzMersenneShadow
open CollatzStrongInduction

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem clocks (a b x : ℕ) : landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]; simp [landing,oddCount,h,c,Nat.add_assoc]

private theorem count_le (t x : ℕ) : oddCount t x≤t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; have := ih (shortcut x); omega

theorem climb (a w : ℕ) (pos : 0<w) :
    landing a (2^a*w-1)=3^a*w-1 ∧ oddCount a (2^a*w-1)=a := by
  induction a generalizing w with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    have wp : 0<2^a*w := by positivity
    have split : 2^(a+1)*w=2*(2^a*w) := by rw [pow_succ]; ring
    have odd : (2^(a+1)*w-1)%2=1 := by rw [split]; omega
    have step : shortcut (2^(a+1)*w-1)=2^a*(3*w)-1 := by
      rw [shortcut,if_neg (by omega),split,show 2^a*(3*w)=3*(2^a*w) by ring]; omega
    obtain ⟨endp,ct⟩ := ih (3*w) (by omega)
    rw [landing,oddCount,step,odd,endp,ct,pow_succ,Nat.mul_assoc]
    omega

private theorem side (t y : ℕ) :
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
    have pt : p≤t := count_le t z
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

/-- Any starting integer at most 2 modulo an aligned translate stays
at most 2 above the corresponding affine leading term. -/
private theorem tube (t y v : ℕ) (small : y≤2^t*v+2) :
    landing t y≤3^(oddCount t y)*v+2 := by
  induction t generalizing y v with
  | zero => simpa [landing,oddCount] using small
  | succ t ih =>
    have scale : 2^(t+1)*v=2*(2^t*v) := by rw [pow_succ]; ring
    rw [scale] at small
    by_cases e : y%2=0
    · have bound : shortcut y≤2^t*v+2 := by rw [shortcut,if_pos e]; omega
      simpa [landing,oddCount,e] using ih (shortcut y) v bound
    · have o : y%2=1 := by omega
      have bound : shortcut y≤2^t*(3*v)+2 := by
        rw [shortcut,if_neg e,show 2^t*(3*v)=3*(2^t*v) by ring]; omega
      have out := ih (shortcut y) (3*v) bound
      rw [landing,oddCount,o,pow_add]; nlinarith only [out]

private theorem absolute_upper (t y : ℕ) : 2^t*(landing t y+1)≤3^t*(y+1) := by
  induction t generalizing y with
  | zero => simp [landing]
  | succ t ih =>
    have step : 2*(shortcut y+1)≤3*(y+1) := by unfold shortcut; split <;> omega
    rw [landing,pow_succ 2 t,pow_succ 3 t]
    nlinarith only [ih (shortcut y),Nat.mul_le_mul_left (3^t) step]

/-- F is a positive power of 2 and K a power of 3. A smaller source and
the specified scale force F<K even with no bound on the lower clock. -/
private theorem compare_scale (F K S y V : ℕ) (kpos : 0<K) (small : y<S-1)
    (budget : 2*K^2≤S) (even : F%2=0) (odd : K%2=1)
    (hi : F*S≤K*(y+V)) (vle : V≤F) : F<K := by
  have sv : 0<S := by omega
  have kv : K*y<K*S := Nat.mul_lt_mul_of_pos_left (by omega) kpos
  have smaller : F*S≤K*y+K*F := by
    have := Nat.mul_le_mul_left K vle; nlinarith only [hi,this]
  have large : 2*K≤S := by nlinarith only [budget,Nat.mul_le_mul_left K (show 1≤K by omega)]
  have fsmall : F<2*K := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_right S bad
    have h2 := Nat.mul_le_mul_right F large
    nlinarith only [smaller,h1,h2,kv]
  by_contra! bad
  have strict : K+1≤F := by omega
  have mul := Nat.mul_le_mul_right S strict
  have sf := Nat.mul_lt_mul_of_pos_left fsmall kpos
  nlinarith only [mul,hi,Nat.mul_le_mul_left K vle,kv,budget,sf]

theorem extra_odds (H S y a b : ℕ) (size : 2*9^H≤S) (pos : 4≤S)
    (ternary : 3^H∣S-4) (small : y<S-1)
    (hit : 2^a*(landing b y+1)=3^a*S) : a+H<oddCount b y := by
  let p := oddCount b y
  have pb : p≤b := count_le b y
  have later : a<b := by
    by_contra! le
    have eq : 2^(a-b)*2^b=2^a := by rw [←pow_add,show a-b+b=a by omega]
    have v := Nat.mul_le_mul_left (2^(a-b)) (absolute_upper b y)
    rw [←Nat.mul_assoc,eq,hit] at v
    have scale : 2^(a-b)*3^b≤3^a := calc
      _ ≤ 3^(a-b)*3^b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
      _ = _ := by rw [←pow_add,show a-b+b=a by omega]
    have gap := Nat.mul_lt_mul_of_pos_left (show y+1<S by omega) (by positivity : 0<3^a)
    nlinarith only [v,Nat.mul_le_mul_right (y+1) scale,gap]
  let L := b-a
  have time : b=L+a := by dsimp [L]; omega
  have Lpos : 0<L := by dsimp [L]; omega
  have eq : 2^b*(landing b y+1)=2^L*(3^a*S) := by
    calc
      _ = (2^L*2^a)*(landing b y+1) := by rw [←pow_add,←time]
      _ = _ := by rw [Nat.mul_assoc,hit]
  obtain ⟨lo,hi⟩ := side b y
  change 3^p*(y+1)≤_ at lo
  change _≤3^p*(y+2^(b-p)) at hi
  rw [eq] at lo hi
  have more : a<p := by
    by_contra! le
    let d := a-p
    have ad : a=p+d := by dsimp [d]; omega
    have exp : b-p=L+d := by omega
    rw [ad,pow_add 3 p d,exp,pow_add 2 L d] at hi
    have tmp : 3^p*((2^L*3^d)*S)≤3^p*(y+2^L*2^d) := by nlinarith only [hi]
    have s := Nat.le_of_mul_le_mul_left tmp (by positivity : 0<3^p)
    have power := Nat.mul_le_mul_left (2^L) (Nat.pow_le_pow_left (by decide : 2≤3) d)
    have base : 1≤2^L*3^d := Nat.succ_le_of_lt (by positivity)
    have mult := Nat.mul_le_mul_right (S-1) base
    have ex : S=(S-1)+1 := by omega
    have sp := congrArg (fun t : ℕ => (2^L*3^d)*t) ex
    nlinarith only [s,power,mult,sp,small]
  by_contra! notmore
  let d := p-a
  have pd : p=a+d := by dsimp [d]; omega
  have dH : d≤H := by change oddCount b y≤a+H at notmore; change p≤a+H at notmore; omega
  have dl : d≤L := by omega
  let K := 3^d
  let F := 2^L
  let V := 2^(b-p)
  have cp : 0<3^a := by positivity
  have lower : K*(y+1)≤F*S := by
    rw [pd,pow_add] at lo
    have u : 3^a*(K*(y+1))≤3^a*(F*S) := by dsimp only [K,F]; nlinarith only [lo]
    exact Nat.le_of_mul_le_mul_left u cp
  have higher : F*S≤K*(y+V) := by
    rw [pd,pow_add] at hi
    rw [←pd] at hi
    have u : 3^a*(F*S)≤3^a*(K*(y+V)) := by dsimp only [K,F,V]; nlinarith only [hi]
    exact Nat.le_of_mul_le_mul_left u cp
  have sq : 2*K^2≤S := by
    have f : K^2=9^d := by dsimp [K]; rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
    rw [f]; exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) dH)).trans size
  have vf : V≤F := Nat.pow_le_pow_right (by decide) (by dsimp [L,V]; omega)
  have kp : 0<K := by dsimp [K]; positivity
  have fe : F%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 Lpos.ne')
  have ko : K%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=d))
  have cheaper := compare_scale F K S y V kp small sq fe ko higher vf
  obtain ⟨Z,hZ⟩ := dvd_trans (pow_dvd_pow 3 dH) ternary
  have base : S=4+K*Z := by change S-4=K*Z at hZ; omega
  have ybound : y≤F*Z+2 := by
    by_contra! bad
    have next := Nat.mul_le_mul_left K (show F*Z+4≤y+1 by omega)
    rw [base] at lower
    nlinarith only [lower,next,cheaper]
  let w := landing L y
  let p0 := oddCount L y
  let p1 := oddCount a w
  let E := a-p1
  have ce := clocks L a y
  rw [←time] at ce
  have count : p=p0+p1 := ce.2
  have spare : p1≤a := count_le _ _
  have split : a=p1+E := by dsimp [E]; omega
  have p0eq : p0=d+E := by omega
  have tubeBound : w≤3^p0*Z+2 := tube L y Z ybound
  have last := (side a w).2
  change 2^a*(landing a w+1)≤3^p1*(w+2^E) at last
  have ep : landing b y=landing a w := ce.1
  rw [←ep,hit] at last
  have ci : 3^E*S≤w+2^E := by
    rw [split,pow_add,Nat.mul_assoc] at last
    exact Nat.le_of_mul_le_mul_left last (by positivity : 0<3^p1)
  rw [base] at ci
  rw [p0eq,pow_add] at tubeBound
  have epos : 0<3^E := by positivity
  have two := Nat.pow_le_pow_left (by decide : 2≤3) E
  dsimp only [K] at ci
  nlinarith only [ci,tubeBound,epos,two]

private theorem ternary_digits (H : ℕ) : ∃ v : ℕ, 4^(3^H)=1+3^(H+1)*v := by
  induction H with
  | zero => exact ⟨1,by decide⟩
  | succ H ih =>
    obtain ⟨v,eq⟩ := ih
    refine ⟨v+3^(H+1)*v^2+3^(2*H+1)*v^3,?_⟩
    rw [pow_succ 3 H,pow_mul 4 (3^H) 3,eq,show H+1+1=(H+1)+1 by omega,
      pow_succ 3 (H+1),show 2*H+1=H+H+1 by omega,pow_succ 3 (H+H),pow_add 3 H H,
      pow_succ 3 H]
    ring

/-- At exponent e=6*3^(H-1)+2 (H≥1), this holds for every smaller
individual source and every joining clock on that source. -/
theorem counterfamily (H a b y : ℕ) :
    let e := 2+2*3^H
    let M := 2^e-1
    y<M → a≤e → landing b y=landing a M → a+H<oddCount b y := by
  intro e M small stop meet
  have scale : 2^e=2^a*2^(e-a) := by rw [←pow_add,show a+(e-a)=e by omega]
  have cp : 0<2^(e-a) := by positivity
  have along := (climb a (2^(e-a)) cp).1
  rw [←scale] at along
  have plus : 2^a*(landing b y+1)=3^a*2^e := by
    rw [meet]; change 2^a*(landing a (2^e-1)+1)=_
    have positive : 0<3^a*2^(e-a) := by positivity
    rw [along,show 3^a*2^(e-a)-1+1=3^a*2^(e-a) by omega,scale]; ring
  have linear : ∀ n : ℕ, 2*n+1≤3^n := by
    intro n; induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have el : 4*H+1≤e := by dsimp only [e]; have := linear H; omega
  have grow : 2*9^H≤2^e := calc
    _ ≤ 2*16^H := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 9≤16) H)
    _ = 2^(4*H+1) := by rw [pow_succ,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) el
  obtain ⟨w,h⟩ := ternary_digits H
  have irr : 2^e=4*(4^(3^H)) := by dsimp only [e]; rw [pow_add,pow_mul]; rfl
  have tz : 3^H∣2^e-4 := by
    refine ⟨12*w,?_⟩; rw [irr,h,pow_succ]
    have eq : 4*(1+3^H*3*w)=4+3^H*(12*w) := by ring
    omega
  exact extra_odds H (2^e) y a b grow (by rw [irr,h]; omega) tz small plus

end CollatzMersenneShadow
