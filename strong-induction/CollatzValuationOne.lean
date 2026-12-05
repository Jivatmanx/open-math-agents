import CollatzWitnessCutoff

/-! A universal smaller-witness switch on s = -2 modulo 2048, without
assuming convergence of the odd part of s+2. -/
namespace CollatzValuationOne
open CollatzStrongInduction CollatzNumericalDescent CollatzForcedTransfer CollatzLatePowers

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private theorem powers_two (e v : ℕ) : Good (2^e*v) ↔ Good v := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2^(e+1)*v=2*(2^e*v) by rw [pow_succ]; ring]; exact (even_step _).trans ih

theorem starting_pair (s : ℕ) :
    landing 2 (4*s+2)=3*s+2 ∧ landing 2 (9*(4*s+2)+2)=9*s+5 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem known_arm (s : ℕ) (pos : 0<s) (known : Good (4*s+2)) (prior : Prior (4*s+2)) :
    Good (27*s+20) := by
  have eq := (starting_pair s).1
  have gb := Eq.mp (congrArg Good eq) ((landing_good 2 _).mp known)
  have gp := prior (3*s+2) (by omega) (by omega) gb
  simpa only [show 9*(3*s+2)+2=27*s+20 by ring] using gp

private theorem fixed_one (t : ℕ) : magnitudeEnd t 1=1 ∧ magnitudeCount t 1=t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change magnitudeEnd t 1=1 ∧ 1+magnitudeCount t 1=t+1
    exact ⟨ih.1,by rw [ih.2]; omega⟩

private theorem fixed_lift (x c v t A Q : ℕ) (clock : A≤t) (rep : x+c=2^t*v)
    (entry : magnitudeEnd A c=1) (q : magnitudeCount A c=Q) :
    landing t x+1=3^(Q+(t-A))*v := by
  obtain ⟨ep,ct⟩ := CollatzExactDepth.mclocks A (t-A) c
  rw [show A+(t-A)=t by omega,entry,(fixed_one _).1] at ep
  rw [show A+(t-A)=t by omega,entry,q,(fixed_one _).2] at ct
  have result := (complementary _ _ _ _ rep).1
  rwa [ep,ct] at result

private theorem witness_size (u s b : ℕ) (size : 3*u+2^b≤4*(s+2)) (large : 16≤s+2) :
    u<4*s+2 := by
  have p : 0<2^b := by positivity
  omega

/-- The first smaller input ends on a power-of-two multiple of the odd
cofactor. Its upper partner lands on the required 3^m*n-1. -/
private theorem one_odd_witness (s d n b L A Q m : ℕ) (prior : Prior (4*s+2))
    (pos : 0<n) (dl : 4≤d) (lpos : 0<L) (w : s+2=2^d*n)
    (clock : A≤b+L) (size : b+L≤d+2) (grade : Q+(b+L-A)+1=m)
    (res : ((2^b)%3=1 ∧ (2^L*n)%9=7) ∨ ((2^b)%3=2 ∧ (2^L*n)%9=4))
    (entry : magnitudeEnd A (3*2^b-2)=1) (qs : magnitudeCount A (3*2^b-2)=Q)
    (gn : Good n) : Good (3^m*n-1) := by
  let f := (2^L*n-1)/3
  let u := 2^b*f
  have ev : 2^L*n=2*(2^(L-1)*n) := by
    conv_lhs => rw [show L=(L-1)+1 by omega,pow_succ]
    ring
  have valpos : 0<2^L*n := by positivity
  have data : 3*f+1=2^L*n ∧ f%2=1 ∧ u%3=2 := by
    dsimp only [u,f]; rw [Nat.mul_mod]
    rcases res with ⟨pb,ff⟩ | ⟨pb,ff⟩ <;> rw [pb] <;> omega
  have gf : Good f := (odd_step f data.2.1).mpr (data.1 ▸ (powers_two L n).mpr gn)
  have gu : Good u := (powers_two b f).mpr gf
  have id : 3*u+2^b=2^(b+L)*n := by
    calc
      _ = 2^b*(3*f+1) := by dsimp [u]; ring
      _ = _ := by rw [data.1,pow_add]; ring
  have wsize := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) size)
  rw [pow_add 2 d 2,show 2^d*2^2*n=4*(2^d*n) by ring,←w] at wsize
  have sp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) dl
  have wmin := Nat.mul_le_mul_left (2^d) (show 1≤n by omega)
  simp only [mul_one] at wmin
  have small : u<4*s+2 := witness_size u s b (id.le.trans wsize)
    (by rw [w]; exact sp.trans wmin)
  have g := prior u small data.2.2 gu
  have pr : (9*u+2)+(3*2^b-2)=2^(b+L)*(3*n) := by
    have bp := Nat.one_le_two_pow (n:=b)
    rw [show 2^(b+L)*(3*n)=3*(2^(b+L)*n) by ring,←id]; omega
  have hit := fixed_lift (9*u+2) (3*2^b-2) (3*n) (b+L) A Q clock pr entry qs
  have scales : 3^(Q+(b+L-A))*(3*n)=3^m*n := by
    rw [←Nat.mul_assoc,←pow_succ,grade]
  rw [scales] at hit
  exact Eq.mp (congrArg Good (show landing (b+L) (9*u+2)=3^m*n-1 by omega))
    ((landing_good (b+L) _).mp g)

private theorem times_pow (d f n : ℕ) (df : f≤d) : 2^d*n=2^f*(2^(d-f)*n) := by
  rw [←Nat.mul_assoc,←pow_add,show f+(d-f)=d by omega]

/-- The second switch uses the signed -13 prefix, ending at -7 with or
without one additional lap. Its lower input is always smaller than s+2. -/
private theorem exit_switch (s d n l : ℕ) (prior : Prior (4*s+2)) (pos : 0<n)
    (choice : l≤1) (enough : 4+3*l≤d) (w : s+2=2^d*n)
    (known : Good (3^(d-2-l)*n-1)) : Good (9*s+5) := by
  let t := 4+3*l
  let e := d-t
  let q := 2+2*l
  let B := 3^q*n
  let a := 2^e*B-1
  have bt : 0<B := by dsimp [B]; positivity
  have bp : 0<2^e*B := by positivity
  have grade : e+q=d-2-l := by dsimp only [e,t,q]; omega
  have link : 3^e*B=3^(d-2-l)*n := by dsimp only [B]; rw [←Nat.mul_assoc,←pow_add,grade]
  have ga : Good a := (odd_run e B bt).mpr (by rw [link]; exact known)
  have qq : 0<q := by dsimp [q]; omega
  have div : 3∣2^e*B := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 qq.ne') n) _
  have eligible : a%3=2 := by dsimp only [a]; omega
  have less : 3^q≤2^t := by dsimp [q,t]; interval_cases l <;> decide
  have scale := times_pow d t n enough
  have sl : 2^e*B≤s+2 := by
    have p := Nat.mul_le_mul_right (2^e*n) less
    change 2^d*n=2^t*(2^e*n) at scale
    dsimp only [B]; rw [w,scale]; nlinarith only [p]
  have sp : 0<s := by
    have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤d by omega)
    have h := Nat.mul_le_mul_left (2^d) (show 1≤n by omega)
    simp only [mul_one] at h; omega
  have gp := prior a (by dsimp only [a]; omega) eligible ga
  have rep : 9*s+5+13=2^t*(9*(2^e*n)) := by
    calc
      _ = 9*(s+2) := by ring
      _ = _ := by rw [w,scale]; dsimp only [e]; ring
  have endp := (complementary t (9*s+5) 13 (9*(2^e*n)) rep).1
  have seed : magnitudeEnd t 13=7 ∧ magnitudeCount t 13=q := by
    dsimp [t,q]; interval_cases l <;> decide
  rw [seed.1,seed.2] at endp
  have id : 2^e*B=a+1 := by dsimp only [a]; omega
  rw [show 3^q*(9*(2^e*n))=9*(2^e*B) by dsimp only [B]; ring,id] at endp
  exact (landing_good t _).mpr (Eq.mpr (congrArg Good (show landing t (9*s+5)=9*a+2 by omega)) gp)

theorem from_core (s d n : ℕ) (eligible : s%3=0) (d7 : 7≤d) (pos : 0<n)
    (w : s+2=2^d*n) (gn : Good n) (prior : Prior (4*s+2)) : Good (9*s+5) := by
  have choices : (s+2)%9=2 ∨ (s+2)%9=8 ∨ (s+2)%9=5 := by omega
  have eight := (times_pow d 3 n (by omega)).symm.trans w.symm
  have two := (times_pow d 1 n (by omega)).symm.trans w.symm
  rcases choices with h|h|h
  · apply exit_switch s d n 0 prior pos (by decide) (by omega) w
    apply one_odd_witness s d n 0 (d-3) 0 0 _ prior pos (by omega) (by omega) w
      (by omega) (by omega) (by omega) (Or.inl ⟨by decide,by omega⟩) (by decide) (by decide) gn
  · apply exit_switch s d n 0 prior pos (by decide) (by omega) w
    apply one_odd_witness s d n 3 (d-1) 6 1 _ prior pos (by omega) (by omega) w
      (by omega) (by omega) (by omega) (Or.inr ⟨by decide,by omega⟩) (by decide) (by decide) gn
  · apply exit_switch s d n 1 prior pos (by decide) (by omega) w
    apply one_odd_witness s d n 1 (d-3) 2 0 _ prior pos (by omega) (by omega) w
      (by omega) (by omega) (by omega) (Or.inr ⟨by decide,by omega⟩) (by decide) (by decide) gn

theorem near_minus_two (s : ℕ) (eligible : s%3=0) (deep : 2^11∣s+2)
    (prior : Prior (4*s+2)) : Good (9*s+5) := by
  obtain ⟨n,id⟩ := deep
  have pos : 0<n := by omega
  have gn : Good n := by
    by_cases one : n=1
    · rw [one]; exact good_one
    · exact CollatzWitnessCutoff.linear_cutoff (4*s+2) n prior (by omega) n pos (le_refl _)
  exact from_core s 11 n eligible (by decide) pos id gn prior

theorem near_transfer (s : ℕ) (eligible : s%3=0) (deep : 2^11∣s+2)
    (prior : Prior (4*s+2)) : Good (9*(4*s+2)+2) :=
  (landing_good 2 _).mpr (Eq.mpr (congrArg Good (starting_pair s).2) (near_minus_two s eligible deep prior))

/-- At ten bits the quotient is 2 modulo 3. Its odd parent is already
inside the ordinary cutoff, including when the quotient itself is even. -/
theorem ten_bit_switch (s : ℕ) (eligible : s%3=0) (deep : 2^10∣s+2)
    (prior : Prior (4*s+2)) : Good (9*s+5) := by
  obtain ⟨n,id⟩ := deep
  have pos : 0<n := by omega
  let t := n/3
  have rep : n=3*t+2 := by
    have a : (1024*n)%3=n%3 := by rw [Nat.mul_mod]; omega
    have mod : n%3=2 := by omega
    dsimp only [t]; omega
  have g : Good n := by
    by_cases tiny : t=0
    · have e : n=2 := by omega
      rw [e]; exact (even_step 1).mpr good_one
    · have b : 4096*((2*t+1)+1)≤4*s+2 := by omega
      have gt := CollatzWitnessCutoff.linear_cutoff _ _ prior b (2*t+1) (by omega) (le_refl _)
      exact Eq.mpr (congrArg Good rep) ((odd_pair t).mp gt)
  exact from_core s 10 n eligible (by decide) pos id g prior

/-- An earlier exit needs only the known lower arm. -/
theorem half_exit (s d n : ℕ) (known : Good (4*s+2)) (prior : Prior (4*s+2))
    (long : 4≤d) (pos : 0<n) (w : s+2=2^d*n) (mode : (3^(d-2)*n)%4=3) :
    Good (9*s+5) := by
  let Y := 3^(d-2)*n
  have rep : 4*s+2+6=2^(d+2)*n := by
    rw [show 4*s+2+6=4*(s+2) by ring,w,pow_add]; ring
  have reach := fixed_lift (4*s+2) 6 n (d+2) 4 1 (by omega) rep (by decide) (by decide)
  rw [show 1+(d+2-4)=(d-2)+1 by omega,pow_succ] at reach
  rw [show 3^(d-2)*3*n=3*Y by dsimp [Y]; ring] at reach
  have upper : Good (3*Y-1) := Eq.mp
    (congrArg Good (show landing (d+2) (4*s+2)=3*Y-1 by omega)) ((landing_good _ _).mp known)
  let a := Y/4
  have row : Y=4*a+3 := by change Y%4=3 at mode; dsimp only [a]; omega
  have e := (CollatzNumericalDescent.last_two a).1
  have g : Good (Y-1) := by
    rw [row] at upper ⊢
    exact any_meeting upper (e.2.trans e.1.symm)
  apply exit_switch s d n 0 prior pos (by decide) (by omega) w
  simpa only [Nat.sub_zero] using g

theorem multiple32 (s : ℕ) (pos : 0<s) (dv : 32∣s) (gz : Good (4*s+2))
    (prior : Prior (4*s+2)) : Good (9*s+5) := by
  have g := known_arm s pos gz prior
  obtain ⟨t,rfl⟩ := dv
  apply any_meeting (a:=5) (b:=5) g
  have a := landing_cylinder 5 5 (9*t)
  have b := landing_cylinder 5 20 (27*t)
  change landing 5 (5+32*(9*t))=2+9*(9*t) at a
  change landing 5 (20+32*(27*t))=2+3*(27*t) at b
  rw [show 9*(32*t)+5=5+32*(9*t) by ring,show 27*(32*t)+20=20+32*(27*t) by ring,a,b]; ring

theorem inverse_switch (s : ℕ) (dy : 16∣s+2) (ternary : s%27=6 ∨ s%27=24)
    (known : Good (4*s+2)) (prior : Prior (4*s+2)) : Good (9*s+5) := by
  obtain ⟨t,dt⟩ := dy
  let b := (16*s+3)/9
  have eq : 9*b=16*s+3 := by dsimp [b]; rcases ternary with r|r <;> omega
  have diag : landing 2 b=4*s+2 := by
    have aa : b%4=3 := by omega
    rw [landing,shortcut,if_neg (show b%2≠0 by omega),landing,shortcut,if_neg (by omega)]
    change (3*((3*b+1)/2)+1)/2=4*s+2; omega
  have gb := (landing_good 2 b).mpr (Eq.mpr (congrArg Good diag) known)
  have high := (complementary 4 (9*s+5) 13 (9*t) (by omega)).1
  change landing 4 (9*s+5)+7=9*(9*t) at high
  rcases ternary with r|r
  · have gp := prior b (by omega) (by omega) gb
    have low := (complementary 8 (9*b+2) 27 t (by omega)).1
    change landing 8 (9*b+2)+7=81*t at low
    exact any_meeting (a:=4) (b:=8) gp (by omega)
  · have g2 := (even_step b).mpr gb
    have gp := prior (2*b) (by omega) (by omega) g2
    have low := (complementary 9 (9*(2*b)+2) 56 t (by omega)).1
    change landing 9 (9*(2*b)+2)+7=81*t at low
    exact any_meeting (a:=4) (b:=9) gp (by omega)

private def smallCycle (n : ℕ) := n=13 ∨ n=19 ∨ n=28 ∨ n=14 ∨ n=7 ∨ n=10 ∨ n=5
private def largeCycle (n : ℕ) := n=34 ∨ n=17 ∨ n=25 ∨ n=37 ∨ n=55 ∨
  n=82 ∨ n=41 ∨ n=61 ∨ n=91 ∨ n=136 ∨ n=68

private theorem trapped (C : ℕ → Prop) (next : ∀ n, C n → C (magnitudeStep n))
    (h n : ℕ) (start : C n) : C (magnitudeEnd h n) := by
  induction h generalizing n with
  | zero => exact start
  | succ h ih => exact ih _ (next _ start)

/-- A family precluding *any* direct meeting within two independently
bounded clocks, including on the full cylinder closed by near_minus_two. -/
theorem no_direct (H s n i j : ℕ) (big : 137≤n) (w : s+2=2^H*n)
    (left : i≤H) (right : j≤H) : landing i (9*s+5)≠landing j (27*s+20) := by
  have a : smallCycle (magnitudeEnd i 13) := by
    apply trapped smallCycle _ i 13 (Or.inl rfl)
    intro x hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold smallCycle <;> decide
  have b : largeCycle (magnitudeEnd j 34) := by
    apply trapped largeCycle _ j 34 (Or.inl rfl)
    intro x hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold largeCycle <;> decide
  have rep1 : 9*s+5+13=2^i*(9*2^(H-i)*n) := by
    rw [show 9*s+5+13=9*(s+2) by ring,w,times_pow H i n left]; ring
  have rep2 : 27*s+20+34=2^j*(27*2^(H-j)*n) := by
    rw [show 27*s+20+34=27*(s+2) by ring,w,times_pow H j n right]; ring
  have hv := (complementary _ _ _ _ rep1).1
  have lv := (complementary _ _ _ _ rep2).1
  let x := magnitudeEnd i 13
  let y := magnitudeEnd j 34
  have div1 : n∣landing i (9*s+5)+x := by rw [show x=magnitudeEnd i 13 by rfl,hv]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have div2 : n∣landing j (27*s+20)+y := by rw [show y=magnitudeEnd j 34 by rfl,lv]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  intro meet
  rw [meet] at div1
  have mod := Nat.ModEq.add_left_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr div1).trans
    (Nat.modEq_zero_iff_dvd.mpr div2).symm)
  change x%n=y%n at mod
  change smallCycle x at a; change largeCycle y at b
  unfold smallCycle at a; unfold largeCycle at b
  have hx : x<n := by omega
  have hy : y<n := by omega
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at mod
  omega

theorem drop_test (s t : ℕ) (prior : Prior (4*s+2))
    (hit : 4096*(landing t (9*s+5)+1)≤4*s+2) : Good (9*s+5) := by
  have positive (i x : ℕ) (hx : 0<x) : 0<landing i x := by
    induction i generalizing x with
    | zero => exact hx
    | succ i ih => apply ih; unfold shortcut; split <;> omega
  exact (landing_good _ _).mpr (CollatzWitnessCutoff.linear_cutoff _ _ prior hit _
    (positive t _ (by omega)) (le_refl _))

private theorem scale_powers (K A B h t : ℕ) (start : K*A^h≤B^h) (step : A≤B) (length : h≤t) :
    K*A^t≤B^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le length
  calc
    _ = (K*A^h)*A^k := by rw [pow_add]; ring
    _ ≤ B^h*B^k := Nat.mul_le_mul start (Nat.pow_le_pow_left step k)
    _ = _ := (pow_add B h k).symm

/-- A bounded test on arbitrary s. Its binomial exceptional set is
estimated in the accompanying note. -/
theorem sparse_odds (s j : ℕ) (large : 100≤j) (size : 2^(5*j)≤s)
    (odds : oddCount (5*j) (9*s+5)≤3*j) (prior : Prior (4*s+2)) : Good (9*s+5) := by
  let t := 5*j
  let x := 9*s+5
  let p := oddCount t x
  have rate := scale_powers (2^16) 27 32 100 j (by decide) (by decide) large
  have hp := Nat.mul_le_mul_left (2^16) (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) odds)
  have po : 2^16*3^p≤2^t := by
    dsimp only [t]; rw [pow_mul 2 5 j]
    rw [pow_mul 3 3 j] at hp
    exact hp.trans rate
  have offRate := scale_powers (2^16) 3 4 100 t (by decide) (by decide) (by dsimp [t]; omega)
  have small : (2:ℕ)^16≤s := (Nat.pow_le_pow_right (by decide) (show 16≤5*j by omega)).trans size
  have fr := CollatzPowers.affine t x
  have rem := (CollatzPowers.offset_bounds t x).1
  change 2^t*landing t x=3^p*x+CollatzPowers.offset t x at fr
  have off : 2^16*CollatzPowers.offset t x ≤ 2^t*s := calc
    _ ≤ 2^16*3^t := Nat.mul_le_mul_left _ rem.le
    _ ≤ 4^t := offRate
    _ = 2^t*2^t := by rw [←mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ size
  have whole : 2^t*(2^16*(landing t x+1))≤2^t*(x+2*s) := by
    nlinarith only [Nat.mul_le_mul_right x po,off,Nat.mul_le_mul_left (2^t) small,
      congrArg (fun u : ℕ => 2^16*u) fr]
  have smaller := Nat.le_of_mul_le_mul_left whole (by positivity : 0<2^t)
  dsimp only [x] at smaller
  apply drop_test s t prior
  omega

end CollatzValuationOne
