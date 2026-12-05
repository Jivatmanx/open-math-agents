import CollatzScoreVisitors

/-! Exact parametrization of positive odd-run / halving visitors.
The factorization with a ternary unit expresses the exact 3-adic valuation. -/
namespace CollatzRunVisitors
open CollatzStrongInduction CollatzLatePowers CollatzExactDepth
open CollatzTriplingCertificate CollatzForcedTransfer CollatzNormalizedCatalogue

set_option autoImplicit false
set_option maxHeartbeats 2500000

def Word (b y l d : ℕ) := oddCount l (3*b)=l ∧
    oddCount d (landing l (3*b))=0 ∧ landing (l+d) (3*b)=y

theorem odds_le (t x : ℕ) : oddCount t x≤t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; have := ih (shortcut x); omega

theorem odds_identity (t x : ℕ) (all : oddCount t x=t) :
    2^t*(landing t x+1)=3^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [landing]
  | succ t ih =>
    rw [oddCount] at all
    have cap := odds_le t (shortcut x)
    have odd : x%2=1 := by omega
    have step : 2*(shortcut x+1)=3*(x+1) := by rw [shortcut,if_neg (by omega)]; omega
    have tail := ih (shortcut x) (by omega)
    rw [landing,pow_succ 2 t,pow_succ 3 t]
    nlinarith only [congrArg (fun n : ℕ => 2*n) tail,congrArg (fun n : ℕ => 3^t*n) step]

theorem even_identity (t x : ℕ) (all : oddCount t x=0) : 2^t*landing t x=x := by
  induction t generalizing x with
  | zero => simp [landing]
  | succ t ih =>
    rw [oddCount] at all
    have ev : x%2=0 := by omega
    have step : 2*(shortcut x)=x := by rw [shortcut,if_pos ev]; omega
    have tail := ih (shortcut x) (by omega)
    rw [landing,pow_succ]; nlinarith only [step,congrArg (fun n : ℕ => 2*n) tail]

theorem halves (t y : ℕ) : landing t (2^t*y)=y ∧ oddCount t (2^t*y)=0 := by
  induction t with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    rw [show 2^(t+1)*y=2*(2^t*y) by rw [pow_succ]; ring,landing,oddCount]
    simpa [shortcut] using ih

theorem exact_exponent {a b u v : ℕ} (nu : u%3≠0) (nv : v%3≠0)
    (eq : 3^a*u=3^b*v) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [pow_zero,Nat.one_mul,show 3^(b+1)*v=3*(3^b*v) by rw [pow_succ]; ring] at eq
      omega
  | succ a ih =>
    rw [show 3^(a+1)*u=3*(3^a*u) by rw [pow_succ]; ring] at eq
    cases b with
    | zero => rw [pow_zero,Nat.one_mul] at eq; omega
    | succ b =>
      rw [show 3^(b+1)*v=3*(3^b*v) by rw [pow_succ]; ring] at eq
      exact congrArg Nat.succ (ih (by omega))

/-- Every admissible word gives these exact data, and every such set of data
gives all the claimed parities, also when d=0 and u is even. -/
theorem parametrization (e q b y l d : ℕ) (size : 3*q+1=2^e) (_py : 0<y) (pl : 0<l) :
    (b<q ∧ b%6=1 ∧ Word b y l d) ↔
    ∃ u : ℕ, 0<u ∧ u%3≠0 ∧ 2^d*y+1=3^l*u ∧
      (2^l*u)%9=4 ∧ 2^l*u<2^e ∧ 3*b+1=2^l*u := by
  constructor
  · rintro ⟨le,tag,high,even,hit⟩
    have run := odds_identity l (3*b) high
    have half := even_identity d (landing l (3*b)) even
    rw [(clocks l d _).1] at hit
    rw [hit] at half
    rw [←half] at run
    have dvd : 3^l∣2^l*(2^d*y+1) := ⟨3*b+1,run⟩
    have cop : Nat.Coprime (3^l) (2^l) := ((by decide : Nat.Coprime 3 2).pow_left l).pow_right l
    obtain ⟨u,rep⟩ := cop.dvd_of_dvd_mul_left dvd
    rw [rep] at run
    have eq : 2^l*u=3*b+1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^l) (by
      calc 3^l*(2^l*u) = 2^l*(3^l*u) := by ring
           _ = _ := run)
    have up : 0<u := by
      by_contra! neg
      have z : u=0 := by omega
      rw [z,Nat.mul_zero] at eq; omega
    have unit : u%3≠0 := by
      intro z
      have dv : 3∣2^l*u := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _
      rw [eq] at dv; omega
    exact ⟨u,up,unit,rep,by rw [eq]; omega,by omega,eq.symm⟩
  · rintro ⟨u,up,_,rep,tag,cap,eq⟩
    have even : (2^l*u)%2=0 := Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    have gb : b%6=1 := by omega
    have start : 3*b=2^l*u-1 := by omega
    obtain ⟨h,c⟩ := CollatzMersenneShadow.climb l u up
    rw [←start] at h c
    rw [←rep,Nat.add_sub_cancel] at h
    obtain ⟨f,p⟩ := halves d y
    exact ⟨by omega,gb,c,h ▸ p,by rw [(clocks l d _).1,h,f]⟩

theorem finite_search (e l d y u : ℕ) (up : 0<u) (rep : 2^d*y+1=3^l*u)
    (small : 2^l*u<2^e) : l<e ∧ 2^d*y+1<3^e := by
  have lt : l<e := by
    by_contra! bad
    have cmp := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    have one := Nat.mul_le_mul_left (2^l) (show 1≤u by omega)
    omega
  have split : 2^e=2^l*2^(e-l) := by rw [←pow_add,show l+(e-l)=e by omega]
  rw [split] at small
  have bound := Nat.lt_of_mul_lt_mul_left small
  have t := Nat.pow_le_pow_left (by decide : 2≤3) (e-l)
  have strict := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le bound t) (by positivity : 0<3^l)
  rw [←pow_add,show l+(e-l)=e by omega] at strict
  exact ⟨lt,rep ▸ strict⟩

theorem automatic_core (q l u : ℕ) (long : 9≤l) (up : 0<u)
    (proper : 2^l*u<3*q+1) : 128*u<q := by
  have m := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) long)
  omega

theorem licensed (q l d y u : ℕ) (prior : Prior q) (up : 0<u) (pl : 0<l)
    (rep : 2^d*y+1=3^l*u) (tag : (2^l*u)%9=4) (size : 2^l*u<3*q+1) (gu : Good u) :
    let b := (2^l*u-1)/3
    b<q ∧ b%6=1 ∧ landing l b=u ∧ Good (3*b) ∧ landing (l+d) (3*b)=y := by
  intro b
  obtain ⟨lo,modu,low,g,high⟩ := ordinary_block prior up pl tag size gu
  refine ⟨lo,modu,low,g,?_⟩
  rw [(clocks l d _).1,high,←rep,Nat.add_sub_cancel,(halves d y).1]

theorem example_7688 :
    (4^10-1)/3=349525 ∧ 2^2*7688+1=3^3*1139 ∧ 1139%3≠0 ∧
    3*3037+1=2^3*1139 ∧ 3037%6=1 ∧ 128*1139<349525 ∧
    349525≤128*3037 ∧ 349525≤128*7688 ∧ landing 3 3037=1139 ∧
    Word 3037 7688 3 2 ∧ landing 5 9111=7688 := by unfold Word; decide +kernel

end CollatzRunVisitors
