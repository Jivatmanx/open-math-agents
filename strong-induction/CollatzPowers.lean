import CollatzStrongInduction

/-!
Exponent induction for powers of three. The imported Good predicate is
ordinary positive Collatz convergence. No analytic coalescence estimate
is an assumption of the deterministic results in this file.
-/
namespace CollatzPowers
open CollatzStrongInduction

def Adjacent (t y : ℕ) : Prop :=
  landing t y=landing t (y+1) ∧ oddCount t y=oddCount t (y+1)

private theorem podd (k : ℕ) : (3^k)%2=1 :=
  Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow)

private theorem first_step (k : ℕ) : shortcut (3^k)=shortcut (3^(k+1)+1) := by
  have ho := podd k
  rw [show 3^(k+1)=3*3^k by rw [pow_succ]; ring]
  simp only [shortcut,if_neg (show ¬3^k%2=0 by omega),
    if_pos (show (3*3^k+1)%2=0 by omega)]

theorem adjacent_iff (k t : ℕ) : Adjacent (t+1) (3^(k+1)) ↔
    landing (t+1) (3^k)=landing (t+1) (3^(k+1)) ∧
    oddCount (t+1) (3^k)=oddCount (t+1) (3^(k+1))+1 := by
  have h := first_step k
  have he : (3^(k+1)+1)%2=0 := by have := podd (k+1); omega
  simp only [Adjacent,landing,oddCount,h,podd,he,Nat.zero_add]
  omega

theorem through_exponents (B : ℕ) (clock : ℕ → ℕ) :
    (∀ k, k≤B → Good (3^k)) ↔
    (∀ k, k+1≤B → ¬Adjacent (clock k+1) (3^(k+1)) → Good (3^(k+1))) := by
  constructor
  · exact fun g k bound _ => g _ bound
  · intro residual k
    induction k with
    | zero => intro _; simpa using good_one
    | succ k ih =>
      intro bound
      by_cases passes : Adjacent (clock k+1) (3^(k+1))
      · have h := ((adjacent_iff k (clock k)).mp passes).1
        exact (landing_good _ _).mpr (h ▸ (landing_good _ _).mp (ih (by omega)))
      · exact residual k bound passes

theorem seven_steps (r : ℕ) :
    landing 7 (3^(27+32*r))=landing 7 (3^(28+32*r)) := by
  let x := 3^(27+32*r)
  have hm := Nat.ModEq.mul_left (3^27)
    (Nat.ModEq.pow r (by decide : 3^32 ≡ 1 [MOD 128]))
  have hx : x%128=59 := by
    dsimp only [x]; rw [pow_add,pow_mul]; simpa [Nat.ModEq] using hm
  let j := x/128
  have eq : x=59+128*j := by dsimp only [j]; omega
  have l := landing_cylinder 7 59 j
  have h := landing_cylinder 7 177 (3*j)
  have lc : landing 7 59=38 ∧ oddCount 7 59=4 := by decide
  have hc : landing 7 177=38 ∧ oddCount 7 177=3 := by decide
  rw [lc.1,lc.2] at l
  rw [hc.1,hc.2] at h
  have scale : 3^(28+32*r)=3*x := by
    dsimp only [x]; rw [show 28+32*r=(27+32*r)+1 by omega,pow_succ]; ring
  change landing 7 x=_
  rw [scale,eq,show 3*(59+128*j)=177+2^7*(3*j) by ring,h]
  rw [show 59+128*j=59+2^7*j by norm_num,l]; ring

private theorem one_step (x : ℕ) : 2*shortcut x=3^(x%2)*x+x%2 := by
  by_cases he : x%2=0
  · simp [shortcut,he]; omega
  · have ho : x%2=1 := by omega
    simp [shortcut,ho]; omega

def offset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => 3^(oddCount t (shortcut x))*(x%2)+2*offset t (shortcut x)

theorem affine (t x : ℕ) :
    2^t*landing t x=3^(oddCount t x)*x+offset t x := by
  induction t generalizing x with
  | zero => simp [landing,oddCount,offset]
  | succ t ih =>
    rw [landing,oddCount,offset,pow_succ 2,pow_add 3]
    have earlier := ih (shortcut x)
    nlinarith only [earlier,congrArg (fun u => 3^(oddCount t (shortcut x))*u) (one_step x)]

private theorem odd_le (t x : ℕ) : oddCount t x≤t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [oddCount]; have := ih (shortcut x); omega

theorem offset_bounds (t x : ℕ) :
    offset t x < 3^t ∧ 3^(oddCount t x) ≤ offset t x+2^t := by
  induction t generalizing x with
  | zero => simp [offset,oddCount]
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih (shortcut x)
    have hp := Nat.pow_le_pow_right (by decide : 0<3) (odd_le t (shortcut x))
    rw [offset,oddCount,pow_succ 3 t,pow_succ 2 t,pow_add]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;> rw [h] <;> simp <;> omega

private theorem aligned_offset {a b : ℕ} (hab : a≤b) (x : ℕ) :
    2^(b-a)*offset a x < 3^b := by
  calc
    _ < 2^(b-a)*3^a := Nat.mul_lt_mul_of_pos_left (offset_bounds a x).1 (by positivity)
    _ ≤ 3^(b-a)*3^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hab]

/-- At short clocks the additive remainder cannot absorb a nonzero multiple
of the common power of three. Comparing the remaining leading terms pins the clocks. -/
private theorem rigid_ordered {i j a b : ℕ} (hab : a ≤ b) (hi : b ≤ i) (hj : b ≤ j)
    (meet : landing a (3^i)=landing b (3^j)) :
    a=b ∧ i+oddCount a (3^i)=j+oddCount b (3^j) := by
  let p := oddCount a (3^i)
  let q := oddCount b (3^j)
  let u := 2^(b-a)*offset a (3^i)
  let v := offset b (3^j)
  have ru : u<3^b := aligned_offset hab _
  have rv : v<3^b := (offset_bounds b _).1
  have l := affine a (3^i)
  have r := affine b (3^j)
  have h : 2^(b-a)*3^(i+p)+u=3^(j+q)+v := calc
    _ = 2^(b-a)*(2^a*landing a (3^i)) := by rw [l,pow_add]; dsimp [u,p]; ring
    _ = 2^b*landing b (3^j) := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hab,meet]
    _ = _ := by rw [r,pow_add]; dsimp [q,v]; ring
  have dl : 3^b ∣ 2^(b-a)*3^(i+p) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
  have dr : 3^b ∣ 3^(j+q) := pow_dvd_pow 3 (by omega)
  have residues := congrArg (fun n : ℕ => n%(3^b)) h
  have uv : u=v := by
    simpa only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dl, Nat.mod_eq_zero_of_dvd dr,
      Nat.mod_eq_of_lt ru,Nat.mod_eq_of_lt rv,Nat.zero_add] using residues
  have lead : 2^(b-a)*3^(i+p)=3^(j+q) := by omega
  have ab : a=b := by
    by_contra ne
    have lift : 2 ∣ 2^(b-a)*3^(i+p) :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rw [lead] at lift
    have ho := podd (j+q)
    omega
  rw [ab,Nat.sub_self,pow_zero,Nat.one_mul] at lead
  exact ⟨ab, Nat.pow_right_injective (by decide : 2≤3) lead⟩

theorem short_rigidity {i j a b H : ℕ} (ha : a ≤ H) (hb : b ≤ H) (hi : H ≤ i) (hj : H ≤ j)
    (meet : landing a (3^i)=landing b (3^j)) :
    a=b ∧ i+oddCount a (3^i)=j+oddCount b (3^j) := by
  rcases le_total a b with h | h
  · exact rigid_ordered h (by omega) (by omega) meet
  · obtain ⟨s,q⟩ := rigid_ordered h (by omega) (by omega) meet.symm
    exact ⟨s.symm,q.symm⟩

private theorem upper_path (b x : ℕ) : 2^b*(landing b x+1) ≤ 3^b*(x+1) := by
  induction b generalizing x with
  | zero => simp [landing]
  | succ b ih =>
    have step : 2*(shortcut x+1)≤3*(x+1) := by unfold shortcut; split <;> omega
    rw [landing,pow_succ 2 b,pow_succ 3 b]
    nlinarith only [ih (shortcut x), Nat.mul_le_mul_left (3^b) step]

theorem exponent_gap {k j a b H : ℕ} (ha : a≤H) (hb : b≤H)
    (meet : landing a (3^k)=landing b (3^j)) : k≤j+H := by
  have low : 3^k≤2^a*landing a (3^k) := by
    rw [affine]
    have p : 0<3^(oddCount a (3^k)) := by positivity
    have h := Nat.mul_le_mul_right (3^k) (show 1≤3^(oddCount a (3^k)) from p)
    simp only [Nat.one_mul] at h
    omega
  have l : 3^k ≤ 2^H*(landing b (3^j)+1) := calc
    _ ≤ _ := low
    _ ≤ _ := by rw [meet]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (by omega)
  have hi : 2^H*(landing b (3^j)+1) ≤ 3^H*(3^j+1) := calc
    _ = 2^(H-b)*(2^b*(landing b (3^j)+1)) := by
      rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hb]
    _ ≤ 3^(H-b)*(3^b*(3^j+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) (upper_path b _)
    _ = _ := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hb]
  have h : 3^k<3^(j+H+1) := calc
    _ ≤ _ := l.trans hi
    _ < 3^H*(3^j*3) := Nat.mul_lt_mul_of_pos_left
      (by have hp : 0<3^j := by positivity
          omega) (by positivity)
    _ = _ := by rw [pow_succ 3 (j+H),pow_add]; ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (show j+H+1≤k by omega))) h

theorem half_exponent {k j a b H : ℕ} (hjk : j<k) (clock : 2*H≤k)
    (ha : a≤H) (hb : b≤H) (meet : landing a (3^k)=landing b (3^j)) :
    LiftMatch (k-j) (3^j) (3^k) := by
  have gap := exponent_gap ha hb meet
  obtain ⟨e,q⟩ := short_rigidity (i:=k) (j:=j) ha hb (by omega) (by omega) meet
  subst b
  exact ⟨a,meet.symm,by omega⟩

private def negStep (c : ℕ) := if c%2=0 then c/2 else (3*c-1)/2

private def negRun : ℕ → ℕ → ℕ
  | 0, c => c
  | s+1, c => negRun s (negStep c)

private theorem neg_step (c : ℕ) : 2*negStep c+c%2=3^(c%2)*c := by
  by_cases he : c%2=0
  · simp [negStep,he]; omega
  · have ho : c%2=1 := by omega
    simp [negStep,ho]; omega

private theorem phase (s x c w : ℕ) (same : x+c=2^s*w) :
    landing s x + negRun s c = 3^(oddCount s x)*w := by
  induction s generalizing x c w with
  | zero => simpa [landing,negRun,oddCount] using same
  | succ s ih =>
    have double : x+c=2*(2^s*w) := by rw [same,pow_succ]; ring
    have parity : c%2=x%2 := by omega
    have nc := neg_step c
    rw [parity] at nc
    have e : 2*(shortcut x+negStep c)=3^(x%2)*(x+c) := by
      nlinarith only [one_step x,nc]
    have st : shortcut x+negStep c=2^s*(3^(x%2)*w) := by
      have h : 2*(shortcut x+negStep c)=2*(2^s*(3^(x%2)*w)) := by
        rw [e,double]; ring
      omega
    rw [landing,negRun,oddCount,ih _ _ _ st,pow_add]; ring

private theorem five_cycle (s c : ℕ) (hc : c=5 ∨ c=7 ∨ c=10) :
    negRun s c=5 ∨ negRun s c=7 ∨ negRun s c=10 := by
  induction s generalizing c with
  | zero => exact hc
  | succ s ih =>
    apply ih
    rcases hc with h | h | h <;> subst c <;> decide

private theorem four_small (s c : ℕ) (hc : c≤4) : negRun s c≤4 := by
  induction s generalizing c with
  | zero => exact hc
  | succ s ih =>
    apply ih
    unfold negStep
    split <;> omega

private theorem negative_rejects {k j s : ℕ} (prior : j<k) (shadow : 2^s ∣ 3^k+5)
    (meet : landing s (3^k)=landing s (3^j))
    (grade : oddCount s (3^j)=oddCount s (3^k)+(k-j)) : False := by
  obtain ⟨w,hw⟩ := shadow
  let q := oddCount s (3^k)
  let p := oddCount s (3^j)
  have ph := phase s (3^k) 5 w hw
  have c := five_cycle s 5 (Or.inl rfl)
  have c5 : 5≤negRun s 5 := by omega
  by_cases near : k=j+1
  · subst k
    cases s with
    | zero => simp [oddCount] at grade
    | succ t =>
      have adj := (adjacent_iff j t).mpr ⟨meet.symm,by simpa using grade⟩
      obtain ⟨hs,hg⟩ := adj
      have other := phase (t+1) (3^(j+1)+1) 4 w (by omega)
      rw [←hs,←hg] at other
      have c4 := four_small (t+1) 4 (le_refl _)
      omega
  have lead : 3^p*3^j=3^q*3^k := by
    rw [←pow_add,←pow_add]
    have e : p+j=q+k := by dsimp [p,q]; omega
    rw [e]
  have hlow := affine s (3^j)
  have hhigh := affine s (3^k)
  change 2^s*landing s (3^j)=3^p*3^j+offset s (3^j) at hlow
  change 2^s*landing s (3^k)=3^q*3^k+offset s (3^k) at hhigh
  rw [←meet,lead] at hlow
  have offeq : offset s (3^j)=offset s (3^k) := by omega
  have absid : 2^s*(landing s (3^k)+negRun s 5)=3^q*(3^k+5) := by
    rw [ph,hw]; dsimp [q]; ring
  have intercept : offset s (3^k)+2^s*negRun s 5=5*3^q := by
    nlinarith only [absid,hhigh]
  have lo := (offset_bounds s (3^j)).2
  rw [offeq] at lo
  change 3^p≤offset s (3^k)+2^s at lo
  have e : q+2≤p := by dsimp [q,p]; omega
  have nine := Nat.pow_le_pow_right (by decide : 0<3) e
  rw [pow_add 3 q 2] at nine
  have cm := Nat.mul_le_mul_left (2^s) c5
  have pos : 0<3^q := by positivity
  omega

/-- An explicit residue in every binary window rules out every earlier power,
with independently chosen clocks, throughout that window. -/
theorem no_prior_in_window {H k j a b : ℕ} (shadow : 2^H ∣ 3^k+5)
    (large : 2*H≤k) (prior : j<k) (ha : a≤H) (hb : b≤H) :
    landing a (3^k)≠landing b (3^j) := by
  intro meet
  have gap := exponent_gap ha hb meet
  obtain ⟨ab,gr⟩ := short_rigidity (i:=k) (j:=j) ha hb (by omega) (by omega) meet
  subst b
  exact negative_rejects prior (dvd_trans (pow_dvd_pow 2 ha) shadow) meet (by omega)

private theorem period_bit (n : ℕ) :
    ∃ u, Odd u ∧ 3^(2^(n+1))=1+2^(n+3)*u := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u+2^(n+2)*u^2,?_,?_⟩
    · obtain ⟨v,hv⟩ := hu
      refine ⟨v+2^(n+1)*u^2,?_⟩
      rw [pow_succ 2 (n+1)]; nlinarith only [hv]
    · rw [pow_succ 2 (n+1),pow_mul 3 (2^(n+1)) 2,he,
        show n+1+3=(n+3)+1 by omega,pow_succ 2 (n+3),pow_succ 2 (n+2)]
      ring

private theorem shadow_seed (n : ℕ) : ∃ k, 2^(n+3) ∣ 3^k+5 := by
  induction n with
  | zero => exact ⟨1,by decide⟩
  | succ n ih =>
    obtain ⟨k,q,hk⟩ := ih
    obtain ⟨u,hu,per⟩ := period_bit n
    have scale : 2^(n+1+3)=2^(n+3)*2 := by
      rw [show n+1+3=(n+3)+1 by omega,pow_succ]
    rw [scale]
    by_cases he : q%2=0
    · refine ⟨k,q/2,?_⟩
      rw [hk,Nat.mul_assoc,show 2*(q/2)=q by omega]
    · have ho := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow (n:=k)).mul hu)
      have pair : 2*((q+3^k*u)/2)=q+3^k*u := by omega
      refine ⟨k+2^(n+1),(q+3^k*u)/2,?_⟩
      rw [pow_add,per,Nat.mul_assoc,pair]
      nlinarith only [hk]

theorem large_shadow_exponents (n K : ℕ) :
    ∃ k≥K, 2^(n+3) ∣ 3^k+5 := by
  obtain ⟨k,hk⟩ := shadow_seed n
  obtain ⟨u,_,he⟩ := period_bit n
  let P := 2^(n+1)
  let M := 2^(n+3)
  have hper : 3^P ≡ 1 [MOD M] := by
    change 3^(2^(n+1))%M=1%M
    rw [he]
    change (1+M*u)%M=1%M
    simp
  have periodic := Nat.ModEq.add_right 5 (Nat.ModEq.mul_left (3^k) (hper.pow K))
  simp only [one_pow,Nat.mul_one] at periodic
  have hbase : 3^k+5 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hk
  have hp : 0<P := by dsimp [P]; positivity
  have ge : 1*K≤P*K := Nat.mul_le_mul_right K hp
  refine ⟨k+P*K,by omega,?_⟩
  rw [pow_add 3 k (P*K),pow_mul 3 P K]
  exact Nat.modEq_zero_iff_dvd.mp (periodic.trans hbase)

theorem count_cylinder (t x v : ℕ) : oddCount t (x+2^t*v)=oddCount t x := by
  induction t generalizing x v with
  | zero => rfl
  | succ t ih =>
    have mod2 : (x+2^(t+1)*v)%2=x%2 := by
      rw [show 2^(t+1)*v=2*(2^t*v) by rw [pow_succ]; ring]; omega
    have s := one_step (x+2^(t+1)*v)
    rw [mod2,pow_succ 2 t] at s
    have h : shortcut (x+2^(t+1)*v)=shortcut x+2^t*(3^(x%2)*v) := by
      rw [pow_succ 2 t]
      nlinarith only [s,one_step x]
    simp only [oddCount,mod2,h,ih]

theorem adjacent_on_residue (t x v : ℕ) :
    Adjacent t (x+2^t*v) ↔ Adjacent t x := by
  unfold Adjacent
  rw [show x+2^t*v+1=(x+1)+2^t*v by omega,
    landing_cylinder,landing_cylinder,count_cylinder,count_cylinder]
  constructor
  · rintro ⟨meet,grade⟩
    rw [grade] at meet
    exact ⟨Nat.add_right_cancel meet,grade⟩
  · rintro ⟨meet,grade⟩
    exact ⟨by rw [grade,meet],grade⟩

private theorem clocks (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]
    simp only [landing,oddCount,h,c,Nat.add_assoc]
    constructor <;> trivial

/-- On the range where every short meeting is rigid, the residue test detects
any actual meeting of adjacent powers, even with two freely selected clocks. -/
theorem exact_predecessor_test (k t : ℕ) (large : t+1≤k) :
    (∃ a≤t+1, ∃ b≤t+1, landing a (3^(k+1))=landing b (3^k)) ↔
    Adjacent (t+1) (3^(k+1)) := by
  constructor
  · rintro ⟨a,ha,b,hb,meet⟩
    obtain ⟨ab,counts⟩ := short_rigidity (i:=k+1) (j:=k) ha hb (by omega) large meet
    subst b
    let extra := t+1-a
    have et : a+extra=t+1 := by dsimp [extra]; omega
    obtain ⟨hl,cl⟩ := clocks a extra (3^k)
    obtain ⟨hh,ch⟩ := clocks a extra (3^(k+1))
    rw [et] at hl cl hh ch
    rw [meet] at hh ch
    exact (adjacent_iff k t).mpr ⟨hl.trans hh.symm,by omega⟩
  · intro h
    exact ⟨t+1,le_refl _,t+1,le_refl _,((adjacent_iff k t).mp h).1.symm⟩

/-- The cylinder giving the lower bound for the true adjacent induction failures. -/
theorem four_step_return (t v : ℕ) :
    Adjacent (4+t) (1+16*v) ↔ Adjacent t (1+9*v) := by
  let y := 1+16*v
  have hp : landing 4 1=1 ∧ oddCount 4 1=2 ∧ landing 4 2=2 ∧ oddCount 4 2=2 := by decide
  have l := landing_cylinder 4 1 v
  have r := landing_cylinder 4 2 v
  have p := count_cylinder 4 1 v
  have q := count_cylinder 4 2 v
  rw [hp.1,hp.2.1] at l
  rw [hp.2.2.1,hp.2.2.2] at r
  rw [hp.2.1] at p
  rw [hp.2.2.2] at q
  change landing 4 y=1+9*v at l
  change landing 4 (2+2^4*v)=2+9*v at r
  change oddCount 4 y=2 at p
  have yy : y+1=2+2^4*v := by dsimp [y]; ring
  obtain ⟨l1,c1⟩ := clocks 4 t y
  obtain ⟨l2,c2⟩ := clocks 4 t (y+1)
  change Adjacent (4+t) y ↔ _
  unfold Adjacent
  rw [l1,l2,c1,c2,l,p,yy,r,q]
  rw [show 2+9*v=1+9*v+1 by omega,Nat.add_left_cancel_iff]

private theorem bernoulli (d : ℕ) : (d+3)*3^d ≤ 3*4^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ 3 d,pow_succ 4 d]
    have h : (d+1+3)*3 ≤ (d+3)*4 := by omega
    nlinarith only [Nat.mul_le_mul_right (3^d) h,ih]

/-- An exponent induction from finitely many actual terminating bases cannot
always find a smaller power using at most half the new exponent on either arm. -/
theorem no_half_clock_induction (B : ℕ) (bases : ∀ i≤B, ∃ t, landing t (3^i)=1) :
    ¬(∀ k, B<k → ∃ j<k, ∃ a b, 2*a≤k ∧ 2*b≤k ∧ landing a (3^k)=landing b (3^j)) := by
  intro steps
  have chain (k : ℕ) : ∃ i, i≤B ∧ i≤k ∧ LiftMatch (k-i) (3^i) (3^k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases base : k≤B
      · exact ⟨k,base,le_refl _,0,rfl,by simp⟩
      obtain ⟨j,hjk,a,b,ha,hb,hm⟩ := steps k (by omega)
      have lim : 2*(max a b)≤k := by omega
      have edge := half_exponent hjk lim (le_max_left _ _) (le_max_right _ _) hm
      obtain ⟨i,hi,hij,h0⟩ := ih j hjk
      have h := match_trans h0 edge
      rw [show j-i+(k-j)=k-i by omega] at h
      exact ⟨i,hi,by omega,h⟩
  classical
  let A (i : Fin (B+1)) := Classical.choose (bases i.val (by omega))
  let cost (i : Fin (B+1)) := 3*(4^(oddCount (A i) (3^i.val))*3^i.val)
  let L := ∑ i : Fin (B+1), cost i
  let k := B+L+1
  obtain ⟨i,hi,hik,h⟩ := chain k
  let f : Fin (B+1) := ⟨i,by omega⟩
  let d := k-i
  have hit : landing (A f) (3^i)=1 := Classical.choose_spec (bases i hi)
  have scale : 3^k=3^d*3^i := by rw [←pow_add]; dsimp only [d]; rw [Nat.sub_add_cancel hik]
  rw [scale] at h
  have bound := match_cost hit h
  have h1 : 4^d≤3^d*(4^(oddCount (A f) (3^i))*3^i) := calc
    _ = 4^d*1 := (Nat.mul_one _).symm
    _ ≤ 4^d*2^(A f) := Nat.mul_le_mul_left _ (Nat.one_le_two_pow (n:=A f))
    _ ≤ _ := bound
  have sc : (d+3)*3^d≤cost f*3^d := calc
    _ ≤ _ := bernoulli d
    _ ≤ _ := Nat.mul_le_mul_left 3 h1
    _ = _ := by dsimp only [cost,f]; ring
  have h2 : d+3≤cost f := Nat.le_of_mul_le_mul_right sc (by positivity)
  have h3 : cost f≤L := Finset.single_le_sum (fun v _ => Nat.zero_le (cost v)) (Finset.mem_univ f)
  dsimp only [d,k] at h2
  omega

end CollatzPowers
