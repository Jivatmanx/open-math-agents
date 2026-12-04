import CollatzExactDepth

/-! Numerical minimality for the exact-depth W=3 mod 4 branch. The prior
is indexed only by the value of the eligible input. -/
namespace CollatzNumericalDescent
open CollatzStrongInduction CollatzLatePowers CollatzForcedTransfer

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def Prior (z : ℕ) : Prop := ∀ a, a<z → a%3=2 → Good a → Good (9*a+2)

def Fails (z : ℕ) : Prop := z%3=2 ∧ Good z ∧ ¬Good (9*z+2)

theorem least_failure (failure : ∃ z, Fails z) : ∃ z, Fails z ∧ Prior z := by
  classical
  refine ⟨Nat.find failure,Nat.find_spec failure,?_⟩
  intro a smaller eligible converges
  by_contra bad
  exact (Nat.find_min failure smaller) ⟨eligible,converges,bad⟩

private theorem first_of_good {v : ℕ} (good : Good v) : ∃ t, FirstHit v t := by
  obtain ⟨a,b,meet⟩ := (eventual_meeting_iff good_one).mp good
  have cycle (i x : ℕ) (start : x=1 ∨ x=2) : landing i x=1 ∨ landing i x=2 := by
    induction i generalizing x with
    | zero => exact start
    | succ i ih => apply ih; rcases start with rfl|rfl <;> decide
  have existsHit : ∃ t, landing t v=1 := by
    rcases cycle b 1 (Or.inl rfl) with one|two
    · exact ⟨a,meet.trans one⟩
    · refine ⟨a+1,?_⟩
      rw [CollatzMinusOneWindow.times,meet,two]; decide
  classical
  exact ⟨Nat.find existsHit,Nat.find_spec existsHit,fun _ lt => Nat.find_min existsHit lt⟩

theorem certified_81 (k v : ℕ) (hk : 252≤k) (hv : v%3=1) (good : Good v)
    (prior : Prior (2^(2*k-1)*v)) : Good (81*(3^k*v)-1) := by
  obtain ⟨j,fv⟩ := first_of_good good
  obtain ⟨u,N,s,eligible,id,first,saving,hit⟩ :=
    CollatzMinusOneWindow.witness_window k (k+4) v j (by omega) (by omega) (by omega) hv fv
  have le : 2^(N+2)≤2^(2*k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have scale := Nat.mul_le_mul_right v le
  rw [pow_add] at scale
  have positive : 0<2^s := by positivity
  have small : 12*u<2^(2*k-1)*v := by nlinarith only [scale,id,positive]
  have gu := (landing_good (N+j) u).mpr (first.1.symm ▸ good_one)
  have upper := (landing_good N _).mp (prior u (by omega) eligible gu)
  rw [hit] at upper
  simpa only [pow_add,show (3:ℕ)^4=81 by decide,
    show 3^k*81*v=81*(3^k*v) by ring] using upper

/-- The two forced suffixes have one and two initial halvings. -/
theorem suffixes (W j B : ℕ) (hj : 2≤j) (pos : 0<B) (id : W=2^j*B+3) :
    let Y := 3^(j-2)*B
    landing j (W-5)=3*Y-1 ∧ landing j (W-7)=Y-1 := by
  let i := j-2
  have time : j=i+2 := by dsimp [i]; omega
  have minPow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj
  have minProd := Nat.mul_le_mul_left (2^j) (show 1≤B by omega)
  simp only [mul_one] at minProd
  have ones (t : ℕ) : magnitudeEnd t 1=1 ∧ magnitudeCount t 1=t := by
    induction t with
    | zero => decide
    | succ t ih =>
      change magnitudeEnd t 1=1 ∧ 1+magnitudeCount t 1=t+1
      exact ⟨ih.1,by rw [ih.2]; omega⟩
  have h2 := CollatzExactDepth.mclocks 1 (i+1) 2
  have h4 := CollatzExactDepth.mclocks 2 i 4
  change magnitudeEnd (1+(i+1)) 2=magnitudeEnd (i+1) 1 ∧
    magnitudeCount (1+(i+1)) 2=0+magnitudeCount (i+1) 1 at h2
  change magnitudeEnd (2+i) 4=magnitudeEnd i 1 ∧ magnitudeCount (2+i) 4=0+magnitudeCount i 1 at h4
  rw [show 1+(i+1)=j by omega,(ones _).1,(ones _).2] at h2
  rw [show 2+i=j by omega,(ones _).1,(ones _).2] at h4
  have e2 := (complementary j (W-5) 2 B (by omega)).1
  have e4 := (complementary j (W-7) 4 B (by omega)).1
  rw [h2.1,h2.2,Nat.zero_add,pow_succ] at e2
  rw [h4.1,h4.2,Nat.zero_add] at e4
  rw [show 3^i*3*B=3*(3^i*B) by ring] at e2
  dsimp only
  exact ⟨by dsimp only [i] at e2; omega,by dsimp only [i] at e4; omega⟩

theorem last_two (a : ℕ) :
    (landing 2 (3*(4*a+3)-1)=3*a+2 ∧ landing 2 ((4*a+3)-1)=3*a+2) ∧
    (landing 2 (3*(4*a+1)-1)=9*a+2 ∧ landing 2 ((4*a+1)-1)=a) := by
  simp only [landing,shortcut]; split_ifs <;> omega

private theorem div_y (r j u B : ℕ) (hr : 7≤r) (id : 9^r*u=2^j*B+3) :
    3∣3^(j-2)*B := by
  have d : 3∣9^r*u := dvd_mul_of_dvd_left
    (dvd_trans (by decide : 3∣9) (dvd_pow_self 9 (by omega))) _
  rw [id] at d
  have dz : 3∣2^j*B := by omega
  have co : Nat.Coprime 3 (2^j) := (by decide : Nat.Coprime 3 2).pow_right j
  exact dvd_mul_of_dvd_right (co.dvd_of_dvd_mul_left dz) _

private theorem control (n k : ℕ) (bound : 2*n≤k) :
    3^n*3^k≤2^n*4^k := by
  obtain ⟨s,rep⟩ := Nat.exists_eq_add_of_le bound
  have p := Nat.pow_le_pow_left (by decide : 27≤32) n
  have t := Nat.pow_le_pow_left (by decide : 3≤4) s
  have h := Nat.mul_le_mul p t
  calc
    _ = 27^n*3^s := by rw [rep,pow_add,pow_mul,
      show 27^n=(3*3^2)^n by rfl,mul_pow]; ring
    _ ≤ 32^n*4^s := h
    _ = _ := by rw [rep,pow_add,pow_mul,show 32^n=(2*4^2)^n by rfl,mul_pow]; ring

/-- A direct integer comparison of a with the original input. -/
theorem smaller (k v r j u B a : ℕ) (hk : 252≤k) (vp : 0<v) (hj : 2≤j)
    (depth : 3^k*v+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3)
    (row : 3^(j-2)*B=4*a+1) (bound : 2*(3*r+j)≤k) :
    a<2^(2*k-1)*v := by
  let n := 3*r+j
  have den : 2^n=2^(3*r)*2^j := by dsimp [n]; rw [pow_add]
  have mult : 9*3^(j-2)=3^j := by
    change 3^2*3^(j-2)=3^j; rw [←pow_add,show 2+(j-2)=j by omega]
  have rp : 9^r≤3^(3*r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have common : 2^n*(9*(4*a+1)) < (9^r*3^j)*(3^k*v+5) := by
    have lt : 2^j*B<9^r*u := by omega
    have pos : 0<2^(3*r)*3^j := by positivity
    have step := Nat.mul_lt_mul_of_pos_left lt pos
    rw [den,←row,depth]
    nlinarith only [step,congrArg (fun z : ℕ => 2^(3*r)*2^j*B*z) mult]
  have cmp := Nat.mul_le_mul_right (3^j) rp
  rw [←pow_add] at cmp
  change 9^r*3^j≤3^n at cmp
  have xgt : 5<3^k*v := by
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤k by omega)
    have v1 := Nat.mul_le_mul_left (3^k) (show 1≤v by omega)
    simp only [mul_one] at v1; omega
  have product := Nat.mul_le_mul cmp (show 3^k*v+5≤2*(3^k*v) by omega)
  have cap := Nat.mul_le_mul_right (2*v) (control n k bound)
  have less : 2^n*(9*(4*a+1)) < 2^n*(2*(4^k*v)) := by
    nlinarith only [common,product,cap]
  have s := Nat.lt_of_mul_lt_mul_left less
  have full : 4^k=2*2^(2*k-1) := by
    calc
      _ = 2^(2*k) := (pow_mul 2 2 k).symm
      _ = _ := by
        conv_lhs => rw [show 2*k=(2*k-1)+1 by omega,pow_succ]
        ring
  rw [full] at s; nlinarith

theorem branch (k v r j u B : ℕ) (hk : 252≤k) (hr : 7≤r) (hj : 2≤j)
    (vo : v%2=1) (vr : v%3=1) (gv : Good v) (bo : B%2=1)
    (depth : 3^k*v+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3)
    (descent : ∀ a, 3^(j-2)*B=4*a+1 → a<2^(2*k-1)*v)
    (prior : Prior (2^(2*k-1)*v)) : Good (9*(2^(2*k-1)*v)+2) := by
  let X := 3^k*v
  let W := 9^r*u
  let Y := 3^(j-2)*B
  have vp : 0<v := by omega
  have xp : 0<X := by dsimp [X]; positivity
  have lo := certified_81 k v hk vr gv prior
  obtain ⟨xh,lh,_,_⟩ := CollatzExactDepth.prefixes r X u (by omega) xp depth
  obtain ⟨xj,lj⟩ := suffixes W j B hj (by omega) exitEq
  change Good (81*X-1) at lo
  have gle := (landing_good (3*r) _).mp lo
  rw [lh] at gle
  have gy := (landing_good j _).mp gle
  rw [lj] at gy
  change Good (Y-1) at gy
  have odd : Y%2=1 := by
    dsimp only [Y]; rw [Nat.mul_mod,Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow),bo]
  have yg : Good (3*Y-1) := by
    let a := Y/4
    rcases (show Y=4*a+1 ∨ Y=4*a+3 by dsimp [a]; omega) with row|row
    · have ea := descent a row
      have d := div_y r j u B hr exitEq
      change 3∣Y at d
      have ga : Good a := by
        have e := (landing_good 2 _).mp gy
        rw [row,(last_two a).2.2] at e; exact e
      have gp := prior a ea (by omega) ga
      apply (landing_good 2 _).mpr
      rw [row,(last_two a).2.1]; exact gp
    · have e := (landing_good 2 _).mp gy
      rw [row,(last_two a).1.2] at e
      apply (landing_good 2 _).mpr; rw [row,(last_two a).1.1]; exact e
  have gx : Good X := by
    apply (landing_good (3*r) _).mpr
    rw [xh]; apply (landing_good j _).mpr; rw [xj]; exact yg
  apply (landing_good (2*k) _).mpr
  rw [CollatzMinusOneWindow.original_upper k v (by omega) vo]
  exact (shortcut_good X).mp gx

theorem bounded_branch (k v r j u B : ℕ) (hk : 252≤k) (hr : 7≤r) (hj : 2≤j)
    (vo : v%2=1) (vr : v%3=1) (gv : Good v) (bo : B%2=1)
    (depth : 3^k*v+5=2^(3*r)*u) (exitEq : 9^r*u=2^j*B+3)
    (bound : 2*(3*r+j)≤k) (prior : Prior (2^(2*k-1)*v)) :
    Good (9*(2^(2*k-1)*v)+2) :=
  branch k v r j u B hk hr hj vo vr gv bo depth exitEq
    (fun a row => smaller k v r j u B a hk (by omega) hj depth exitEq row bound) prior

private def firstTest : ℕ → ℕ → Bool
  | 0,x => decide (x=1)
  | t+1,x => if x=1 then false else firstTest t (shortcut x)

private theorem tested (t x : ℕ) (check : firstTest t x=true) : FirstHit x t := by
  induction t generalizing x with
  | zero => exact ⟨by simpa [firstTest,landing] using check,by omega⟩
  | succ t ih =>
    by_cases eq : x=1
    · simp [firstTest,eq] at check
    · have tail := ih (shortcut x) (by simpa [firstTest,eq] using check)
      refine ⟨tail.1,?_⟩
      intro i lt
      cases i with
      | zero => exact eq
      | succ i => exact tail.2 i (by omega)

theorem numerical_example :
    let v := 268567147
    let X := 3^252*v
    let z := 2^503*v
    let W := 9^7*((X+5)/2^21)
    let B := (W-3)/16
    let a := (9*B-1)/4
    (X+5)%2^22=2^21 ∧ (W-3)%32=16 ∧ 9*B=4*a+1 ∧ a<z ∧
    FirstHit a 2236 ∧ FirstHit z 620 := by
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    tested _ _ (by decide +kernel),tested _ _ (by decide +kernel)⟩

end CollatzNumericalDescent
