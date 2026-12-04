import CollatzExactDepth

/-! The exit W = 3 modulo 2^(C+2) defeats all shifts through h+C. -/
namespace CollatzExactObstruction
open CollatzStrongInduction CollatzForcedTransfer CollatzExactDepth

set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem mag_step (n : ℕ) : 2*magnitudeStep n+n%2=3^(n%2)*n := by
  by_cases e : n%2=0
  · simp [magnitudeStep,e]; omega
  · have z : n%2=1 := by omega
    simp [magnitudeStep,z]; omega

private theorem mag_lift (t c v : ℕ) :
    magnitudeEnd t (c+2^t*v)=magnitudeEnd t c+3^(magnitudeCount t c)*v ∧
    magnitudeCount t (c+2^t*v)=magnitudeCount t c := by
  induction t generalizing c v with
  | zero => simp [magnitudeEnd,magnitudeCount]
  | succ t ih =>
    have mul : 2^(t+1)*v=2*(2^t*v) := by rw [pow_succ]; ring
    have p : (c+2^(t+1)*v)%2=c%2 := by rw [mul]; omega
    have old := mag_step c
    have next := mag_step (c+2^(t+1)*v)
    rw [p] at next
    have move : magnitudeStep (c+2^(t+1)*v)=magnitudeStep c+2^t*(3^(c%2)*v) := by
      rw [mul] at next ⊢
      nlinarith only [old,next]
    obtain ⟨ep,cnt⟩ := ih (magnitudeStep c) (3^(c%2)*v)
    constructor
    · change magnitudeEnd t (magnitudeStep (c+2^(t+1)*v))=
        magnitudeEnd t (magnitudeStep c)+3^(c%2+magnitudeCount t (magnitudeStep c))*v
      rw [move,ep,pow_add]; ring
    · change (c+2^(t+1)*v)%2+magnitudeCount t (magnitudeStep (c+2^(t+1)*v))=
        c%2+magnitudeCount t (magnitudeStep c)
      rw [p,move,cnt]

private def Closed (c : ℕ) := c=0 ∨ c=1 ∨ c=5 ∨ c=7 ∨ c=10
private instance (c : ℕ) : Decidable (Closed c) := by unfold Closed; infer_instance

private theorem closed_end (t c : ℕ) (hc : Closed c) : Closed (magnitudeEnd t c) := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
    apply ih
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem small_end (t c : ℕ) (hc : c≤1) : magnitudeEnd t c≤1 := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
    apply ih; interval_cases c <;> decide

private theorem strong_large (c : ℕ) (large : 16≤c) :
    28*(3^(magnitudeCount 3 c)*c)≤243*magnitudeEnd 3 c := by
  let i : Fin 8 := ⟨c%8,by omega⟩
  let n := c/8
  have base (j : Fin 8) :
      28*(3^(magnitudeCount 3 j.val)*(j.val+16)) ≤
        243*(magnitudeEnd 3 j.val+2*3^(magnitudeCount 3 j.val)) := by
    fin_cases j <;> decide
  have nle : 2≤n := by dsimp [n]; omega
  have inc := Nat.mul_le_mul_left (3^(magnitudeCount 3 i.val)) nle
  have b := base i
  have rep : c=i.val+2^3*n := by dsimp [i,n]; omega
  obtain ⟨ep,cnt⟩ := mag_lift 3 i.val n
  nth_rw 1 [rep]; rw [cnt]
  rw [rep,ep]
  nlinarith only [b,inc]

/-- Two uniform inequalities, obtained from eight three-letter words. -/
theorem block_bounds (c : ℕ) :
    (1<magnitudeEnd 3 c → 3^(magnitudeCount 3 c)*c≤9*magnitudeEnd 3 c) ∧
    (¬Closed (magnitudeEnd 6 c) → 28*(3^(magnitudeCount 3 c)*c)≤243*magnitudeEnd 3 c) := by
  by_cases big : 16≤c
  · have h := strong_large c big
    exact ⟨fun _ => by omega,fun _ => h⟩
  · have le : c≤15 := by omega
    interval_cases c <;> decide

private theorem weak_prefix (r c : ℕ) (terminal : 1<magnitudeEnd (3*r) c) :
    3^(magnitudeCount (3*r) c)*c≤9^r*magnitudeEnd (3*r) c := by
  induction r generalizing c with
  | zero => simp [magnitudeEnd,magnitudeCount]
  | succ r ih =>
    obtain ⟨ep,ct⟩ := mclocks 3 (3*r) c
    rw [show 3*(r+1)=3+3*r by omega,ep] at terminal
    have alive : 1<magnitudeEnd 3 c := by
      by_contra! small; have := small_end (3*r) _ small; omega
    have localBound := (block_bounds c).1 alive
    have tail := ih _ terminal
    rw [show 3*(r+1)=3+3*r by omega,ep,ct,pow_add,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (3^(magnitudeCount (3*r) (magnitudeEnd 3 c))) localBound,tail]

private theorem terminal_two (i r c : ℕ) (before : i<r) (endp : magnitudeEnd (3*r) c=2) :
    28^i*(3^(magnitudeCount (3*r) c)*c) ≤ 27^i*(9^r*2) := by
  induction i generalizing r c with
  | zero =>
    have w := weak_prefix r c (by omega); simpa [endp] using w
  | succ i ih =>
    obtain ⟨j,eq⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
    have rem : i<j := by omega
    have split : 3*r=3+3*j := by omega
    obtain ⟨ep,ct⟩ := mclocks 3 (3*j) c
    have tailhit : magnitudeEnd (3*j) (magnitudeEnd 3 c)=2 := by rwa [split,ep] at endp
    have safe : ¬Closed (magnitudeEnd 6 c) := by
      intro bad
      have e : 3*r=6+(3*r-6) := by omega
      have result := closed_end (3*r-6) _ bad
      have id : magnitudeEnd (3*r) c=magnitudeEnd (3*r-6) (magnitudeEnd 6 c) := by
        nth_rw 1 [e]; exact (mclocks _ _ _).1
      rw [←id,endp] at result; exact (by decide : ¬Closed 2) result
    have b := (block_bounds c).2 safe
    have mid := ih j _ rem tailhit
    rw [split,ct,pow_add 3,eq,pow_succ 28 i,pow_succ 27 i,pow_succ 9 j]
    nlinarith only [Nat.mul_le_mul_left (28^i*3^(magnitudeCount (3*j) (magnitudeEnd 3 c))) b,mid]

/-- No possible signed state can satisfy both the prefix and the required
number of even departures after the exit. -/
theorem incompatible (r d a : ℕ) (large : 7≤r)
    (grade : d+magnitudeCount (3*r) (5*3^d+1)+1=2*r+a)
    (low : 3^a<magnitudeEnd (3*r) (5*3^d+1))
    (high : magnitudeEnd (3*r) (5*3^d+1)≤3^a+2^a) : False := by
  let w := 5*3^d+1
  let c := magnitudeEnd (3*r) w
  let q := magnitudeCount (3*r) w
  change d+q+1=2*r+a at grade
  change 3^a<c at low; change c≤3^a+2^a at high
  have ap : 0<3^a := by positivity
  have prod : 9^r*3^a=3^d*3^q*3 := by
    change (3^2)^r*3^a=3^d*3^q*3^1
    rw [←pow_mul,←pow_add,←pow_add,←pow_add,grade]
  have weak : 3^q*w≤9^r*c := weak_prefix r w (by change 1<c; omega)
  have norm : 5*3^a<3*c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9^r)
    dsimp only [w] at weak
    have qp : 0<3^q := by positivity
    nlinarith only [weak,prod,qp]
  have zero : a=0 := by
    by_contra ua
    obtain ⟨b,ab⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
    have z := Nat.pow_le_pow_left (by decide : 2≤3) b
    rw [ab,pow_succ 3 b] at norm
    rw [ab,pow_succ 2 b,pow_succ 3 b] at high; omega
  have two : c=2 := by rw [zero] at low high; omega
  have bound := terminal_two 6 r w (by omega) two
  change 28^6*(3^q*w)≤27^6*(9^r*2) at bound
  dsimp only [w] at bound
  rw [zero,pow_zero,Nat.mul_one] at prod
  rw [prod] at bound
  have good : 0<3^d*3^q := by positivity
  have qp : 0<3^q := by positivity
  norm_num1 at bound
  nlinarith only [bound,good,qp]

private theorem mag_odds (t c : ℕ) : magnitudeCount t c≤t := by
  induction t generalizing c with
  | zero => simp [magnitudeCount]
  | succ t ih => rw [magnitudeCount]; have := ih (magnitudeStep c); omega

private theorem mag_evens (t c : ℕ) :
    c≤2^(t-magnitudeCount t c)*magnitudeEnd t c := by
  induction t generalizing c with
  | zero => simp [magnitudeCount,magnitudeEnd]
  | succ t ih =>
    have bound := ih (magnitudeStep c)
    have count := mag_odds t (magnitudeStep c)
    have step := mag_step c
    rw [magnitudeCount,magnitudeEnd]
    by_cases e : c%2=0
    · rw [e,pow_zero,Nat.one_mul] at step
      rw [e,show t+1-(0+magnitudeCount t (magnitudeStep c))=(t-magnitudeCount t (magnitudeStep c))+1 by omega,pow_succ]
      nlinarith only [step,bound]
    · have f : c%2=1 := by omega
      rw [f,pow_one] at step
      rw [f,show t+1-(1+magnitudeCount t (magnitudeStep c))=t-magnitudeCount t (magnitudeStep c) by omega]
      omega

private theorem ones (t : ℕ) : magnitudeEnd t 1=1 ∧ magnitudeCount t 1=t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change magnitudeEnd t 1=1 ∧ 1+magnitudeCount t 1=t+1
    exact ⟨ih.1,by rw [ih.2]; omega⟩

private theorem twos (s : ℕ) (pos : 0<s) : magnitudeEnd s 2=1 ∧ magnitudeCount s 2=s-1 := by
  obtain ⟨t,rfl⟩ : ∃ t, s=t+1 := ⟨s-1,by omega⟩
  change magnitudeEnd t 1=1 ∧ 0+magnitudeCount t 1=t+1-1
  simpa using ones t

private theorem ots (t x : ℕ) : oddCount t x≤t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; have := ih (shortcut x); omega

/-- At W=3 the high arm ends at the virtual value -1. The other arm
must start at a negative virtual value of magnitude at most 2^a, where
a counts its even departures. -/
private theorem suffix (s C n x y : ℕ) (pos : 0<s) (hs : s≤C)
    (hi : x+2=3*(2^C*n)) (meet : landing s x=landing s y) :
    ∃ a D, a+oddCount s y=s ∧ 0<D ∧ D≤2^a ∧ y+D=3^a*(2^C*n) ∧ oddCount s x+1=s := by
  let B := 2^(C-s)*n
  have split : 2^s*B=2^C*n := by dsimp only [B]; rw [←Nat.mul_assoc,←pow_add,show s+(C-s)=C by omega]
  have src : x+2=2^s*(3*B) := by rw [hi,←split]; ring
  obtain ⟨xend,xcount⟩ := complementary s x 2 (3*B) src
  obtain ⟨em,cm⟩ := twos s pos
  rw [em,cm,←Nat.mul_assoc,←pow_succ,show s-1+1=s by omega,meet] at xend
  rw [cm] at xcount
  let a := s-oddCount s y
  have aq : a+oddCount s y=s := by dsimp [a]; have := ots s y; omega
  let U := 3^a*B
  have base : 2^s*U=3^a*(2^C*n) := by dsimp only [U]; rw [←split]; ring
  have coeff : 3^(oddCount s y)*U=3^s*B := by
    dsimp only [U]; rw [←Nat.mul_assoc,←pow_add,show oddCount s y+a=s by omega]
  by_cases le : 2^s*U≤y
  · let v := y-2^s*U
    have rep : y=v+2^s*U := by dsimp [v]; omega
    have ec : oddCount s y=oddCount s v := by nth_rw 1 [rep]; exact CollatzPowers.count_cylinder _ _ _
    rw [ec] at coeff
    have e := landing_cylinder s v U
    rw [←rep,coeff] at e; omega
  · let D := 2^s*U-y
    have rep : y+D=2^s*U := by dsimp [D]; omega
    obtain ⟨endp,cnt⟩ := complementary _ _ _ _ rep
    rw [←cnt,coeff] at endp
    have d1 : magnitudeEnd s D=1 := by omega
    have cost := mag_evens s D
    rw [d1,Nat.mul_one,←cnt] at cost
    exact ⟨a,D,aq,by dsimp [D]; omega,cost,rep.trans base,by omega⟩

private theorem after_halves (b t w : ℕ) :
    landing (b+t) (2^b*w)=landing t w ∧ oddCount (b+t) (2^b*w)=oddCount t w := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_add,show 2^(b+1)*w=2*(2^b*w) by rw [pow_succ]; ring,landing,oddCount]
    simpa [shortcut] using ih

private theorem even_credit (b t y : ℕ) (bt : b≤t) (div : 2^b∣y) :
    3^(oddCount t y)*(y+2^b)≤2^t*(landing t y+1) := by
  obtain ⟨w,rfl⟩ := div
  let s := t-b
  have eq : t=b+s := by dsimp [s]; omega
  have basic : 3^(oddCount s w)*(w+1)≤2^s*(landing s w+1) := by
    rw [Nat.mul_add,Nat.mul_add,CollatzPowers.affine]
    have h := (CollatzPowers.offset_bounds s w).2; omega
  obtain ⟨ep,cnt⟩ := after_halves b s w
  rw [eq,ep,cnt,pow_add]
  nlinarith only [Nat.mul_le_mul_left (2^b) basic]

private theorem below (r k m u C n a : ℕ) (hr : 7≤r) (lower : m<k)
    (id : 3^k+5=2^(3*r)*u) (W : 9^r*u=3*(1+2^C*n))
    (grade : m+oddCount (3*r) (3^m-1)+1=k+2*r+a) :
    3^a*(2^C*n)≤landing (3*r) (3^m-1) := by
  let q := oddCount (3*r) (3^m-1)
  let f := 2*r+a-1
  change m+q+1=k+2*r+a at grade
  have lead : 3^q*3^m=3^f*3^k := by
    rw [←pow_add,←pow_add]; congr 1; dsimp [f]; omega
  have scale : 3^f*u=3^a*(1+2^C*n) := by
    have pow : 3^f*3=3^a*9^r := by
      change 3^f*3^1=3^a*(3^2)^r
      rw [←pow_add,←pow_mul,←pow_add,show f+1=a+2*r by dsimp [f]; omega]
    have m1 := congrArg (fun z : ℕ => z*u) pow
    have m2 := congrArg (fun z : ℕ => 3^a*z) W
    nlinarith only [m1,m2]
  have goalScale : 2^(3*r)*(3^a*(1+2^C*n))=3^q*3^m+5*3^f := by
    rw [←scale,lead,show 2^(3*r)*(3^f*u)=3^f*(2^(3*r)*u) by ring,←id]; ring
  have pm : 0<3^m := by positivity
  have force (b : ℕ) (bt : b≤3*r) (div : 2^b∣3^m-1) (gt : 5*3^f < 3^q*(2^b-1)) :
      3^a*(2^C*n)≤landing (3*r) (3^m-1) := by
    have e := even_credit b (3*r) (3^m-1) bt div
    change 3^q*(3^m-1+2^b)≤_ at e
    have bp : 0<2^b := by positivity
    rw [show 3^m-1+2^b=3^m+(2^b-1) by omega,Nat.mul_add] at e
    have less : 2^(3*r)*(3^a*(1+2^C*n))<2^(3*r)*(landing (3*r) (3^m-1)+1) := by
      rw [goalScale]; omega
    have slim := Nat.lt_of_mul_lt_mul_left less
    have ap : 0<3^a := by positivity
    rw [Nat.mul_add,Nat.mul_one] at slim; omega
  by_cases far : m+2≤k
  · have odd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=m))
    have div : 2^1∣3^m-1 := ⟨(3^m-1)/2,by omega⟩
    apply force 1 (by omega) div
    have p := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show f+2≤q by dsimp [f]; omega)
    rw [pow_add] at p
    have v : 0<3^f := by positivity
    omega
  · have km : k=m+1 := by omega
    have dz : (4:ℕ)∣3^k+5 := dvd_trans (pow_dvd_pow 2 (show 2≤3*r by omega)) ⟨u,id⟩
    obtain ⟨v,z⟩ := dz
    rw [km,pow_succ] at z
    apply force 2 (by omega) ⟨(3^m-1)/4,by omega⟩
    rw [show q=f+1 by dsimp [f]; omega,pow_succ]
    have vpos : 0<3^f := by positivity
    omega

theorem obstruction (r C k u n : ℕ) (hr : 7≤r) (large : 2*(3*r+C)≤k)
    (id : 3^k+5=2^(3*r)*u) (W : 9^r*u=3*(1+2^C*n)) (m i j : ℕ)
    (hi : i≤3*r+C) (hj : j≤3*r+C) : landing i (3^k)≠landing j (3^m-1) := by
  intro hit
  have meet : landing i (3^k*1)=landing j (3^m*1-1) := by simpa only [Nat.mul_one] using hit
  obtain ⟨same,counts⟩ := CollatzMinusOneObstruction.rigid (by decide : 0<(1:ℕ)) (by omega) large hi hj meet
  subst j
  simp only [Nat.mul_one] at counts
  by_cases early : i≤3*r
  · exact CollatzMinusOneObstruction.no_minus_one_in_window (by omega) (by omega)
      ⟨u,id⟩ m i i early early hit
  let s := i-3*r
  have time : i=3*r+s := by dsimp [s]; omega
  obtain ⟨ep,p⟩ := high_prefix r (3^k) u id
  let x := landing (3*r) (3^k)
  let y := landing (3*r) (3^m-1)
  let q := oddCount (3*r) (3^m-1)
  have hsrc : x+2=3*(2^C*n) := by dsimp only [x]; omega
  rw [time,(clocks _ _ _).1,(clocks (3*r) s (3^m-1)).1] at hit
  rw [time,(clocks _ _ _).2,(clocks (3*r) s (3^m-1)).2,p] at counts
  change k+(2*r+oddCount s x)=m+(q+oddCount s y) at counts
  obtain ⟨a,D,aq,dp,db,far,afterHi⟩ := suffix s C n x y (by dsimp [s]; omega)
    (by omega) hsrc hit
  have gr : m+q+1=k+2*r+a := by omega
  by_cases low : m<k
  · have e := below r k m u C n a hr low id W gr
    change 3^a*(2^C*n)≤y at e; omega
  · obtain ⟨d,md⟩ := Nat.exists_eq_add_of_le (show k≤m by omega)
    let w := 5*3^d+1
    have pm : 0<3^m := by positivity
    have rep : (3^m-1)+w=2^(3*r)*(3^d*u) := by
      calc
        _ = 3^m+5*3^d := by dsimp only [w]; omega
        _ = (3^k+5)*3^d := by rw [md,pow_add]; ring
        _ = _ := by rw [id]; ring
    obtain ⟨val,od⟩ := complementary (3*r) (3^m-1) w (3^d*u) rep
    let c := magnitudeEnd (3*r) w
    change q=magnitudeCount (3*r) w at od
    have eq : d+magnitudeCount (3*r) w+1=2*r+a := by omega
    change y+c=3^(magnitudeCount (3*r) w)*(3^d*u) at val
    have scale : (3^(magnitudeCount (3*r) w)*3^d)*3=9^r*3^a := by
      change (3^(magnitudeCount (3*r) w)*3^d)*3^1=(3^2)^r*3^a
      rw [←pow_add,←pow_add,←pow_mul,←pow_add,show magnitudeCount (3*r) w+d+1=2*r+a by omega]
    have identity : y+c=3^a*(1+2^C*n) := by
      nlinarith only [val,congrArg (fun v : ℕ => v*u) scale,congrArg (fun v : ℕ => 3^a*v) W]
    rw [Nat.mul_add,Nat.mul_one] at identity
    exact incompatible r d a hr eq (by change 3^a<c; omega) (by change c≤_; omega)

theorem counterfamily (J K : ℕ) :
    ∃ h≥J, ∃ k≥max K (max 252 (2*(h+J))),
      2^h∣3^k+5 ∧ ¬2^(h+1)∣3^k+5 ∧
      ∀ m i j, i≤h+J → j≤h+J → landing i (3^k)≠landing j (3^m-1) := by
  let r := J+7
  let h := 3*r
  let A := 3^(2*r-1)
  have hr : 7≤r := by dsimp [r]; omega
  have Aodd : Odd A := (by decide : Odd (3:ℕ)).pow
  obtain ⟨k,large,u,id,res⟩ := weighted_realize r (J+2) 1
    (max K (max 252 (2*(h+J)))) A (by omega) Aodd
  have big : 1<2^(J+2) := by
    exact Nat.one_lt_pow (by omega) (by decide)
  change (A*u)%2^(J+2)=1%2^(J+2) at res
  rw [Nat.mod_eq_of_lt big] at res
  let z := (A*u)/2^(J+2)
  have rep : A*u=1+2^(J+2)*z := by
    have eq := Nat.mod_add_div (A*u) (2^(J+2)); rw [res] at eq
    exact eq.symm
  have W : 9^r*u=3*(1+2^J*(4*z)) := by
    have aj : 9^r=3*A := by
      dsimp only [A]; change (3^2)^r=3^1*3^(2*r-1)
      rw [←pow_mul,←pow_add,show 1+(2*r-1)=2*r by omega]
    rw [aj,Nat.mul_assoc,rep,pow_add 2 J 2]; ring
  have odd : u%2=1 := by
    have rem := congrArg (fun v : ℕ => v%2) rep
    have even : 2^(J+2)*z=2*(2*(2^J*z)) := by rw [pow_add]; ring
    rw [Nat.mul_mod,Nat.odd_iff.mp Aodd,Nat.one_mul,even] at rem; omega
  have exactDepth : ¬2^(h+1)∣3^k+5 := by
    rintro ⟨b,eq⟩
    change 3^k+5=2^h*u at id
    rw [id,pow_succ, Nat.mul_assoc] at eq
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^h) eq; omega
  refine ⟨h,by dsimp [h,r]; omega,k,large,⟨u,id⟩,exactDepth,?_⟩
  intro m i j hi hj
  exact obstruction r J k u (4*z) hr (by change 2*(h+J)≤k; omega) id W m i j hi hj

end CollatzExactObstruction
