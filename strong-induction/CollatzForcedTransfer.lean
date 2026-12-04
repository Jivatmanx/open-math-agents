import CollatzLatePowers
import CollatzExponentRefinement
import Mathlib.Tactic

/-! Fixed-input transitions for the directed Collatz transfer. The odd-clock
comparison supplies a sufficient terminal condition, not its universal validity. -/
namespace CollatzForcedTransfer
open CollatzStrongInduction

private theorem one (x : ℕ) : 2*shortcut x=3^(x%2)*x+x%2 := by
  by_cases h : x%2=0
  · simp [shortcut,h]; omega
  · have e : x%2=1 := by omega
    simp [shortcut,e]; omega

private theorem times (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
      oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]; simp only [landing,oddCount,h,c,Nat.add_assoc]
    constructor <;> trivial

theorem first_forced {z : ℕ} (hz : z%3=2) :
    (z%2=0 → shortcut z%3=1 ∧ shortcut (9*z+2)=9*shortcut z+1) ∧
    (z%2=1 → shortcut z%9=8 ∧ shortcut (9*z+2)=9*shortcut z-1) := by
  constructor <;> intro parity
  · simp only [shortcut,if_pos parity,if_pos (show (9*z+2)%2=0 by omega)]
    constructor <;> omega
  · simp only [shortcut,if_neg (show z%2≠0 by omega),if_neg (show (9*z+2)%2≠0 by omega)]
    constructor <;> omega

theorem second_forced (z : ℕ) :
    (z%12=8 → landing 2 z%3=2 ∧ landing 2 (9*z+2)=27*landing 2 z+2) ∧
    (z%12=2 → landing 2 z%9=2 ∧ landing 2 (9*z+2)=3*landing 2 z-1) ∧
    (z%12=5 → landing 2 z%9=4 ∧ landing 2 (9*z+2)=27*landing 2 z-1) ∧
    (z%12=11 → landing 2 z%27=26 ∧ landing 2 (9*z+2)=3*landing 2 z-2) := by
  simp only [landing,shortcut]
  refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> split_ifs <;> omega

/-- Fixed orientation avoids fractional offsets when the two odd counts cross. -/
def carry (d t x y : ℕ) : ℤ :=
  (3:ℤ)^(oddCount t x)*landing t y - (3:ℤ)^(d+oddCount t y)*landing t x

theorem forced_parity (d t x y : ℕ) :
    (landing t y:ℤ)%2 = ((landing t x:ℤ)+carry d t x y)%2 := by
  have odd (n : ℕ) : (3^n:ℤ)%2=1 := by
    exact_mod_cast Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=n))
  unfold carry
  simp only [Int.add_emod,Int.sub_emod,Int.mul_emod,odd,one_mul,Int.emod_emod]
  omega

theorem forced_carry (d t x y : ℕ) :
    let e := landing t x%2
    let f := landing t y%2
    2*carry d (t+1) x y =
      3^(e+f)*carry d t x y+
      (3:ℤ)^(oddCount t x+e)*f-(3:ℤ)^(d+oddCount t y+f)*e := by
  dsimp only
  obtain ⟨lx,px⟩ := times t 1 x
  obtain ⟨ly,py⟩ := times t 1 y
  change landing (t+1) x=shortcut (landing t x) at lx
  change landing (t+1) y=shortcut (landing t y) at ly
  have q1 (u : ℕ) : oddCount 1 u=u%2 := by simp [oddCount]
  rw [q1] at px py
  have H (u : ℕ) : (2:ℤ)*shortcut u=3^(u%2)*(u:ℤ)+(u%2:ℕ) := by exact_mod_cast one u
  unfold carry
  rw [lx,ly,px,py]
  simp only [pow_add]
  nlinarith only [
    congrArg (fun b : ℤ => (3:ℤ)^(oddCount t x)*3^(landing t x%2)*b) (H (landing t y)),
    congrArg (fun b : ℤ => (3:ℤ)^d*3^(oddCount t y)*3^(landing t y%2)*b) (H (landing t x))]

/-- A negative integer offset stays strictly negative until the count
difference would change sign. In particular a first drop from level 1
to level 0 places the target strictly below the current known arm. -/
theorem negative_step {d x y : ℕ} (negative : y<3^d*x)
    (oriented : x%2≤d+y%2) :
    shortcut y < 3^(d+y%2-x%2)*shortcut x := by
  let nextD := d+y%2-x%2
  have eq : nextD+x%2=d+y%2 := by dsimp [nextD]; omega
  have scales : 3^nextD*3^(x%2)=3^(y%2)*3^d := by
    rw [←pow_add,←pow_add,eq,Nat.add_comm d (y%2)]
  have sy := one y
  have sx := congrArg (fun b => 3^nextD*b) (one x)
  have diff := Nat.mul_le_mul_left (3^(y%2)) (show y+1≤3^d*x from negative)
  have slack : y%2<3^(y%2) := by
    rcases (show y%2=0 ∨ y%2=1 by omega) with e | e <;> rw [e] <;> decide
  change shortcut y<3^nextD*shortcut x
  nlinarith only [sx,sy,diff,slack,congrArg (fun b => b*x) scales,
    Nat.zero_le (3^nextD*(x%2))]

theorem prefix_endpoints (t r n : ℕ) :
    landing t (r+2^t*n)=landing t r+3^(oddCount t r)*n ∧
    landing t (9*(r+2^t*n)+2)=landing t (9*r+2)+3^(oddCount t (9*r+2))*(9*n) := by
  refine ⟨landing_cylinder _ _ _,?_⟩
  rw [show 9*(r+2^t*n)+2=(9*r+2)+2^t*(9*n) by ring,landing_cylinder]

private theorem even_run (a u : ℕ) : landing a (2^a*u)=u := by
  induction a with
  | zero => simp [landing]
  | succ a ih =>
    rw [show 2^(a+1)*u=2*(2^a*u) by rw [pow_succ]; ring,landing]
    simpa [shortcut] using ih

private theorem minus_run (a u : ℕ) (hu : 0<u) :
    landing a (2^a*u-1)=3^a*u-1 := by
  induction a generalizing u with
  | zero => simp [landing]
  | succ a ih =>
    have hpos : 0<2^a*u := by positivity
    have st : shortcut (2*(2^a*u)-1)=3*(2^a*u)-1 := by
      rw [shortcut,if_neg (by omega)]; omega
    rw [show 2^(a+1)*u=2*(2^a*u) by rw [pow_succ]; ring,landing,st,
      show 3*(2^a*u)=2^a*(3*u) by ring,ih _ (by omega),pow_succ]; ring

private theorem odd_to_core {w u a : ℕ} (hw : Odd w) (ha : 0<a) (h : 3*w+1=2^a*u) :
    landing a w=u := by
  obtain ⟨j,rfl⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  have hs : shortcut w=2^j*u := by
    have odd := Nat.odd_iff.mp hw
    rw [shortcut,if_neg (by omega),h,show 2^(j+1)*u=2*(2^j*u) by rw [pow_succ]; ring]
    simp
  rw [landing,hs,even_run]

/-- At the next odd state of a known cofactor w, the actual target 3*w
has had a whole run of odd moves, regardless of the desired next bit. -/
theorem cofactor_block {w u a : ℕ} (hw : Odd w) (hu : 0<u) (ha : 0<a)
    (h : 3*w+1=2^a*u) :
    landing a w=u ∧ landing a (3*w)=3^a*u-1 := by
  refine ⟨odd_to_core hw ha h,?_⟩
  rw [show 3*w=2^a*u-1 by omega,minus_run _ _ hu]

def magnitudeStep (c : ℕ) : ℕ := if c%2=0 then c/2 else (3*c-1)/2

def magnitudeEnd : ℕ → ℕ → ℕ
  | 0,c => c
  | t+1,c => magnitudeEnd t (magnitudeStep c)

def magnitudeCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,c => c%2 + magnitudeCount t (magnitudeStep c)

private theorem magnitude_one (c : ℕ) : 2*magnitudeStep c+c%2=3^(c%2)*c := by
  by_cases e : c%2=0
  · simp [magnitudeStep,e]; omega
  · have o : c%2=1 := by omega
    simp [magnitudeStep,o]; omega

theorem complementary (a n c u : ℕ) (h : n+c=2^a*u) :
    landing a n+magnitudeEnd a c=3^(magnitudeCount a c)*u ∧
    oddCount a n=magnitudeCount a c := by
  induction a generalizing n c u with
  | zero => simpa [landing,oddCount,magnitudeEnd,magnitudeCount] using h
  | succ a ih =>
    have even : n+c=2*(2^a*u) := by rw [h,pow_succ]; ring
    have parity : n%2=c%2 := by omega
    have p := one n
    rw [parity] at p
    have st : 2*(shortcut n+magnitudeStep c)=3^(c%2)*(n+c) := by
      nlinarith only [p,magnitude_one c]
    have next : shortcut n+magnitudeStep c=2^a*(3^(c%2)*u) := by
      have e : 2*(shortcut n+magnitudeStep c)=2*(2^a*(3^(c%2)*u)) := by
        rw [st,even]; ring
      omega
    obtain ⟨result,count⟩ := ih _ _ _ next
    rw [landing,magnitudeEnd,oddCount,magnitudeCount,parity,count,result,pow_add]
    exact ⟨by ring,rfl⟩

theorem scaled_cofactor_block (s : ℕ) {w u a : ℕ} (hw : Odd w) (ha : 0<a)
    (h : 3*w+1=2^a*u) :
    landing a w=u ∧ landing a (3^(s+1)*w)+magnitudeEnd a (3^s)=
      3^(s+magnitudeCount a (3^s))*u := by
  have relation : 3^(s+1)*w+3^s=2^a*(3^s*u) := by
    rw [pow_succ]; nlinarith only [congrArg (fun z => 3^s*z) h]
  obtain ⟨out,_⟩ := complementary _ _ _ _ relation
  exact ⟨odd_to_core hw ha h,by rw [out,pow_add]; ring⟩

theorem terminal_family (j : ℕ) :
    ∃ w, Odd w ∧ w%3=1 ∧ landing (6*j+9) (2*w)=1 ∧
      landing (6*j+9) (9*(2*w)+2)=3^(6*j+8)-1 := by
  let a := 6*j+8
  let w := (2^a-1)/3
  have eq : 2^a=(2^6)^j*256 := by dsimp only [a]; rw [pow_add,pow_mul]; ring
  have modeq := Nat.ModEq.mul_right 256 (Nat.ModEq.pow j (by decide : 2^6 ≡ 1 [MOD 9]))
  have residue : 2^a%9=4 := by simpa [Nat.ModEq,eq] using modeq
  have parity : 2^a%2=0 := by rw [eq]; omega
  have spec : Odd w ∧ w%3=1 ∧ 3*w+1=2^a := by
    dsimp only [w]
    exact ⟨Nat.odd_iff.mpr (by omega),by omega,by omega⟩
  obtain ⟨lo,hi⟩ := cofactor_block (a:=a) (u:=1) spec.1 (by decide) (by dsimp [a]; omega)
    (by simpa using spec.2.2)
  have sync : shortcut (shortcut (9*(2*w)+2))=shortcut (3*w) := by
    have ow := Nat.odd_iff.mp spec.1
    simp only [shortcut,if_pos (show (9*(2*w)+2)%2=0 by omega),
      if_pos (show ((9*(2*w)+2)/2)%2=0 by omega),if_neg (show (3*w)%2≠0 by omega)]
    omega
  refine ⟨w,spec.1,spec.2.1,?_,?_⟩
  · change landing a (shortcut (2*w))=1
    simpa [shortcut] using lo
  · have align : landing (a+1) (9*(2*w)+2)=landing a (3*w) := by
      change landing (6*j+7) (shortcut (shortcut (9*(2*w)+2)))=landing (6*j+7) (shortcut (3*w))
      rw [sync]
    exact align.trans (by simpa using hi)

/-- Odd-to-odd path with cumulative shortcut clocks. Record a block of one
odd move and all following halvings, so that both endpoints are odd. -/
structure OddPath where
  value : ℕ → ℕ
  clock : ℕ → ℕ
  zero : clock 0=0
  odd : ∀ i, Odd (value i)
  grows : ∀ i, clock i<clock (i+1)
  equation : ∀ i, 2^(clock (i+1))*value (i+1)=2^(clock i)*(3*value i+1)

theorem OddPath.block (P : OddPath) (i : ℕ) :
    landing (P.clock (i+1)-P.clock i) (P.value i)=P.value (i+1) := by
  have ex : P.clock i+(P.clock (i+1)-P.clock i)=P.clock (i+1) := by have := P.grows i; omega
  have eq := P.equation i
  nth_rw 1 [←ex] at eq
  rw [pow_add,Nat.mul_assoc] at eq
  have unscaled := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(P.clock i)) eq
  exact odd_to_core (P.odd i) (by have := P.grows i; omega) unscaled.symm

theorem OddPath.fate (P : OddPath) (i : ℕ) : Good (P.value 0) ↔ Good (P.value i) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have h := landing_good (P.clock (i+1)-P.clock i) (P.value i)
    rw [P.block] at h
    exact ih.trans h

/-- A division-free version of the weighted maximum principle: control of
the initial scaled ratio and all prefix clock ratios controls the endpoint. -/
theorem clock_envelope (X Y : OddPath) (n P Q : ℕ)
    (start : Q*Y.value 0≤P*X.value 0)
    (prefixes : ∀ i<n, Q*2^(Y.clock i)≤P*2^(X.clock i)) :
    Q*(2^(Y.clock n)*Y.value n)≤P*(2^(X.clock n)*X.value n) := by
  induction n with
  | zero => simpa only [X.zero,Y.zero,pow_zero,Nat.one_mul] using start
  | succ n ih =>
    have before := ih (fun i hi => prefixes i (by omega))
    have offset := prefixes n (by omega)
    rw [X.equation,Y.equation]
    nlinarith only [before,offset]

theorem terminal_bound (X Y : OddPath) (n K : ℕ) (hit : X.value n=1)
    (start : 2^(X.clock n)*Y.value 0≤(K*2^(Y.clock n))*X.value 0)
    (prefixes : ∀ i<n,
      2^(X.clock n)*2^(Y.clock i)≤K*2^(Y.clock n)*2^(X.clock i)) :
    Y.value n≤K := by
  have h := clock_envelope X Y n (K*2^(Y.clock n)) (2^(X.clock n)) start prefixes
  rw [hit,Nat.mul_one] at h
  have scaled : (2^(X.clock n)*2^(Y.clock n))*Y.value n ≤
      (2^(X.clock n)*2^(Y.clock n))*K := by
    calc
      _ = _ := Nat.mul_assoc _ _ _
      _ ≤ _ := h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

theorem drawdown_transfer (X Y : OddPath) (n K : ℕ) (base : Through K)
    (hit : X.value n=1)
    (start : 2^(X.clock n)*Y.value 0≤K*2^(Y.clock n)*X.value 0)
    (prefixes : ∀ i<n,
      2^(X.clock n)*2^(Y.clock i)≤K*2^(Y.clock n)*2^(X.clock i)) : Good (Y.value 0) := by
  have hv := terminal_bound X Y n K hit start prefixes
  obtain ⟨v,e⟩ := Y.odd n
  exact (Y.fate n).mpr (base _ (by omega) hv)

theorem exact_one (X Y : OddPath) (n : ℕ) (hit : X.value (n+1)=1)
    (start : 2^(X.clock (n+1))*Y.value 0≤4*2^(Y.clock (n+1))*X.value 0)
    (prefixes : ∀ i<n+1, 2^(X.clock (n+1))*2^(Y.clock i)≤
      4*2^(Y.clock (n+1))*2^(X.clock i)) : Y.value (n+1)=1 := by
  have small := terminal_bound X Y (n+1) 4 hit start prefixes
  have odd := Nat.odd_iff.mp (Y.odd (n+1))
  have mult : ¬3 ∣ Y.value (n+1) := by
    intro hd
    have all : 3 ∣ 2^(Y.clock n)*(3*Y.value n+1) := by
      rw [←Y.equation]
      exact dvd_mul_of_dvd_right hd _
    have cop : Nat.Coprime 3 (2^(Y.clock n)) := (by decide : Nat.Coprime 3 2).pow_right _
    have impossible := cop.dvd_of_dvd_mul_left all
    omega
  omega

set_option maxRecDepth 8192 in
theorem wrong_fixed_power :
    landing 5 28=26 ∧ landing 5 27=71 ∧ landing 6 28=13 ∧ landing 6 27=107 ∧
    landing 64 27=20 ∧ landing 7 9=20 := by decide

set_option exponentiation.threshold 8192 in
theorem fixed_class_after_disagreement {k : ℕ} (hk : k%4096=1939) :
    Good (3^(k-1)) → Good (3^k) :=
  CollatzExponentRefinement.power_certificate (T:=14) (R:=13787) (by decide)
    (by omega) hk (by decide) (by decide) (by unfold CollatzPowers.Adjacent; decide)

private theorem hit_from_good {n : ℕ} (h : Good n) : ∃ a, landing a n=1 := by
  obtain ⟨a,b,meet⟩ := (CollatzLatePowers.eventual_meeting_iff good_one).mp h
  have cycle (m : ℕ) : landing (2*m) 1=1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)=2*m+2 by omega,(times (2*m) 2 1).1,ih]; decide
  refine ⟨a+b,?_⟩
  rw [(times a b n).1,meet,←(times b b 1).1,show b+b=2*b by omega,cycle]

theorem all_iff_terminal : (∀ n, 0<n → Good n) ↔
    ∀ z, z%3=2 → ∀ m, landing m z=1 → Good (landing m (9*z+2)) := by
  constructor
  · intro all z _ m _
    exact all _ (CollatzLateBase.land_pos m (by omega))
  · intro term
    apply all_iff_directed.mpr
    intro z hz good
    obtain ⟨m,hit⟩ := hit_from_good good
    exact (landing_good m _).mpr (term z hz m hit)

set_option exponentiation.threshold 512 in
/-- A cofactor family of actual terminating inputs. Both w and 3*w
reach the same power of two in five steps. -/
theorem explicit_cofactors (j : ℕ) :
    ∃ w, w%6=1 ∧ landing 5 w=2^(7+54*j) ∧
      landing 5 (3*w)=2^(7+54*j) ∧ Good w ∧ Good (3*w) := by
  let N := 2^(7+54*j)
  have modp := Nat.ModEq.mul_left 128 ((by decide : 2^54 ≡ 1 [MOD 81]).pow j)
  have residue : N%81=47 := by
    dsimp only [N]; rw [pow_add,pow_mul]; simpa [Nat.ModEq] using modp
  let b := (N-20)/27
  have repr : N=47+81*(N/81) := by omega
  have nonneg := Nat.zero_le (N/81)
  have qb : b=1+3*(N/81) := by dsimp only [b]; omega
  have eb : N=20+27*b ∧ b%3=1 := by omega
  let w := 23+32*b
  have l := landing_cylinder 5 23 b
  have r := landing_cylinder 5 69 (3*b)
  have p : landing 5 23=20 ∧ oddCount 5 23=3 := by decide
  have q : landing 5 69=20 ∧ oddCount 5 69=2 := by decide
  rw [p.1,p.2] at l
  rw [q.1,q.2] at r
  have low : landing 5 w=N := l.trans eb.1.symm
  have high : landing 5 (3*w)=N := by
    rw [show 3*w=69+2^5*(3*b) by dsimp [w]; ring,r,eb.1]; ring
  have g := (landing_good (7+54*j) N).mpr
    (show Good (landing (7+54*j) N) from
      (by have h := even_run (7+54*j) 1
          simp only [Nat.mul_one] at h
          rw [show N=2^(7+54*j) from rfl,h]; exact good_one))
  exact ⟨w,by dsimp [w]; omega,low,high,(landing_good 5 w).mpr (low ▸ g),
    (landing_good 5 (3*w)).mpr (high ▸ g)⟩

/-- The exact endpoint of every lifted cofactor, once the finite train's
representatives share an endpoint and an exponent-adjusted odd count. -/
theorem train_lift (t r d n : ℕ)
    (aligned : ∀ i≤d, landing t (3^i*r)=landing t r ∧
      i+oddCount t (3^i*r)=oddCount t r) :
    ∀ i≤d, landing t (3^i*(r+2^t*n))=landing t r+3^(oddCount t r)*n := by
  intro i hi
  obtain ⟨meet,counts⟩ := aligned i hi
  rw [show 3^i*(r+2^t*n)=3^i*r+2^t*(3^i*n) by ring,landing_cylinder,meet,
    ←Nat.mul_assoc,←pow_add,show oddCount t (3^i*r)+i=oddCount t r by omega]

theorem terminating_train {t r d n E : ℕ}
    (aligned : ∀ i≤d, landing t (3^i*r)=landing t r ∧
      i+oddCount t (3^i*r)=oddCount t r)
    (target : landing t r+3^(oddCount t r)*n=2^E) :
    ∀ i≤d, Good (3^i*(r+2^t*n)) := by
  intro i hi
  apply (landing_good t _).mpr
  rw [train_lift t r d n aligned i hi,target]
  apply (landing_good E _).mpr
  have root := even_run E 1
  simp only [Nat.mul_one] at root
  rw [root]
  exact good_one

end CollatzForcedTransfer
