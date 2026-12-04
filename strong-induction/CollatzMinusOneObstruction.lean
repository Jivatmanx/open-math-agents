import CollatzForcedTransfer

/-! Independent-clock exclusion for the entire family 3^m-1 when the
power 3^k shadows the signed 5,7,10 magnitude cycle. -/
namespace CollatzMinusOneObstruction
open CollatzStrongInduction CollatzPowers CollatzForcedTransfer

set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem odds_le (t n : ℕ) : oddCount t n≤t := by
  induction t generalizing n with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; have := ih (shortcut n); omega

private theorem split_pow (H t : ℕ) (le : t≤H) : 2^(H-t)*2^t=2^H := by
  rw [←pow_add,show (H-t)+t=H by omega]

private theorem upper (t n : ℕ) : 2^t*(landing t n+1)≤3^t*(n+1) := by
  induction t generalizing n with
  | zero => simp [landing]
  | succ t ih =>
    have step : 2*(shortcut n+1)≤3*(n+1) := by unfold shortcut; split <;> omega
    rw [landing,pow_succ 2 t,pow_succ 3 t]
    nlinarith only [ih (shortcut n),Nat.mul_le_mul_left (3^t) step]

private theorem gap {k m a b H v : ℕ} (hv : 0<v) (ha : a≤H) (hb : b≤H)
    (meet : landing a (3^k*v)=landing b (3^m*v-1)) : k<m+H := by
  have pos : 0<3^m*v := by positivity
  have lower : 3^k*v≤2^a*landing a (3^k*v) := by
    rw [affine]
    have p : 1≤3^(oddCount a (3^k*v)) := Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right (3^k*v) p; simp only [one_mul] at this; omega
  have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have hi := upper b (3^m*v-1)
  rw [show 3^m*v-1+1=3^m*v by omega] at hi
  have result : 3^k*v<3^(m+H)*v := calc
    _ ≤ 2^a*landing a (3^k*v) := lower
    _ ≤ 2^H*landing b (3^m*v-1) := by rw [meet]; exact Nat.mul_le_mul_right _ le
    _ < 2^H*(landing b (3^m*v-1)+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2^(H-b)*(2^b*(landing b (3^m*v-1)+1)) := by rw [←Nat.mul_assoc,split_pow _ _ hb]
    _ ≤ 3^(H-b)*(3^b*(3^m*v)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) hi
    _ = _ := by rw [←Nat.mul_assoc,←pow_add,show H-b+b=H by omega,pow_add 3 m H]; ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) bad))) result

private theorem independent (i j A B : ℕ) (h : 2^i*3^A=2^j*3^B) :
    i=j ∧ A=B := by
  have oa := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=A))
  have ob := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=B))
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp only [pow_zero,one_mul] at h; exact ⟨rfl,Nat.pow_right_injective (by decide) h⟩
    | succ j =>
      have e : 3^A=2*(2^j*3^B) := by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using h
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have e : 2*(2^i*3^A)=3^B := by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using h
      omega
    | succ j =>
      have e : 2*(2^i*3^A)=2*(2^j*3^B) := by simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using h
      obtain ⟨ab,gr⟩ := ih j (by omega)
      exact ⟨by omega,gr⟩

private theorem shifted_bound (H t n : ℕ) (le : t≤H) :
    2^(H-t)*offset t n<3^H ∧ 2^(H-t)*3^(oddCount t n)≤3^H := by
  have e : 3^(H-t)*3^t=3^H := by rw [←pow_add,show H-t+t=H by omega]
  have factor := Nat.pow_le_pow_left (by decide : 2≤3) (H-t)
  constructor
  · calc
      _ < 2^(H-t)*3^t := Nat.mul_lt_mul_of_pos_left (offset_bounds _ _).1 (by positivity)
      _ ≤ 3^(H-t)*3^t := Nat.mul_le_mul_right _ factor
      _ = _ := e
  · rw [←e]; exact Nat.mul_le_mul factor (Nat.pow_le_pow_right (by decide) (odds_le _ _))

theorem rigid {k m a b H v : ℕ} (hv : 0<v) (hH : 1≤H) (large : 2*H≤k) (ha : a≤H) (hb : b≤H)
    (meet : landing a (3^k*v)=landing b (3^m*v-1)) :
    a=b ∧ k+oddCount a (3^k*v)=m+oddCount b (3^m*v-1) := by
  let y := 3^m*v-1
  let p := oddCount a (3^k*v)
  let q := oddCount b y
  let U := 2^(H-a)*offset a (3^k*v)
  let V := 2^(H-b)*offset b y
  let E := 2^(H-b)*3^q
  let L := 2^(H-a)*3^(k+p)
  let R := 2^(H-b)*3^(m+q)
  have ky := gap hv ha hb meet
  have pos : 0<3^m*v := by positivity
  have yp : y+1=3^m*v := by dsimp [y]; omega
  have l : L*v+U=2^H*landing a (3^k*v) := by
    rw [show 2^H*landing a (3^k*v)=2^(H-a)*(2^a*landing a (3^k*v)) by rw [←Nat.mul_assoc,split_pow _ _ ha],affine]
    dsimp only [L,U,p]; rw [pow_add]; ring
  have r : 2^H*landing b y+E=R*v+V := by
    rw [show 2^H*landing b y=2^(H-b)*(2^b*landing b y) by rw [←Nat.mul_assoc,split_pow _ _ hb],affine]
    have coeff : 3^(m+q)*v=3^q*(y+1) := by rw [yp,pow_add]; ring
    dsimp only [R,V,E]
    rw [Nat.mul_assoc (2^(H-b)) (3^(m+q)) v,coeff]; dsimp only [q]; ring
  have joint : L*v+(U+E)=R*v+V := by
    change landing a (3^k*v)=landing b y at meet; rw [meet] at l; omega
  let M := 3^(H+1)
  have dl : M ∣ L := dvd_mul_of_dvd_right (pow_dvd_pow 3 (show H+1≤k+p by omega)) _
  have dr : M ∣ R := dvd_mul_of_dvd_right (pow_dvd_pow 3 (show H+1≤m+q by omega)) _
  have ub : U<3^H := (shifted_bound _ _ _ ha).1
  have vb : V<3^H := (shifted_bound _ _ _ hb).1
  have eb : E≤3^H := (shifted_bound _ _ _ hb).2
  have ml : U+E<M := by dsimp [M]; rw [pow_succ]; omega
  have mr : V<M := by dsimp [M]; rw [pow_succ]; omega
  have e := congrArg (fun t => t%M) joint
  have uv : U+E=V := by
    simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dl v),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dr v),
      Nat.mod_eq_of_lt ml,Nat.mod_eq_of_lt mr,Nat.zero_add] using e
  obtain ⟨cl,gr⟩ := independent (H-a) (H-b) (k+p) (m+q)
    (Nat.eq_of_mul_eq_mul_right hv (show L*v=R*v by omega))
  exact ⟨by omega,gr⟩

private def Cycle (c : ℕ) : Prop := c=5 ∨ c=7 ∨ c=10

private theorem cycle_step {c : ℕ} (h : Cycle c) : Cycle (magnitudeStep c) := by
  rcases h with rfl|rfl|rfl <;> unfold Cycle <;> decide

private theorem cycle_end (t c : ℕ) (h : Cycle c) : Cycle (magnitudeEnd t c) := by
  induction t generalizing c with
  | zero => exact h
  | succ t ih => exact ih _ (cycle_step h)

private theorem cycle_inj (t c w : ℕ) (hc : Cycle c) (hw : Cycle w)
    (hit : magnitudeEnd t c=magnitudeEnd t w) : c=w := by
  induction t generalizing c w with
  | zero => exact hit
  | succ t ih =>
    have h := ih _ _ (cycle_step hc) (cycle_step hw) hit
    rcases hc with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
      first | rfl | (exfalso; revert h; decide)

private theorem small_end (t w : ℕ) (hw : w≤4) : magnitudeEnd t w≤4 := by
  induction t generalizing w with
  | zero => exact hw
  | succ t ih => apply ih; unfold magnitudeStep; split <;> omega

private theorem odd_step (c : ℕ) (o : c%2=1) : 2*magnitudeStep c+1=3*c := by
  rw [magnitudeStep,if_neg (by omega)]; omega

/-- An orbit joining the 5-cycle has a larger per-odd multiplication
factor outside the cycle. The powers of 20/7 compare its entire prefix. -/
private theorem cost (t c w : ℕ) (hc : Cycle c)
    (hit : magnitudeEnd t c=magnitudeEnd t w) :
    (w:ℚ)*(20/7:ℚ)^(magnitudeCount t w) ≤ (c:ℚ)*(20/7:ℚ)^(magnitudeCount t c) := by
  induction t generalizing c w with
  | zero => change c=w at hit; subst w; rfl
  | succ t ih =>
    by_cases same : c=w
    · subst w; rfl
    have lowOdd : w%2=1 → 7≤w := by
      intro odd
      by_contra! small
      by_cases tiny : w≤4
      · have z := small_end (t+1) w tiny
        have cy := cycle_end (t+1) c hc
        rw [hit] at cy; rcases cy with e|e|e <;> omega
      · have five : w=5 := by omega
        exact same (cycle_inj (t+1) c w hc (Or.inl five) hit)
    have high : 2*(magnitudeStep c:ℚ)≤(c:ℚ)*(20/7:ℚ)^(c%2) := by
      rcases hc with rfl|rfl|rfl <;> norm_num [magnitudeStep]
    have low : (w:ℚ)*(20/7:ℚ)^(w%2)≤2*(magnitudeStep w:ℚ) := by
      by_cases e : w%2=0
      · have z : 2*magnitudeStep w=w := by rw [magnitudeStep,if_pos e]; omega
        have zr : (2:ℚ)*magnitudeStep w=w := by exact_mod_cast z
        rw [e,pow_zero,mul_one]; exact zr.symm.le
      · have f : w%2=1 := by omega
        have z : (2:ℚ)*magnitudeStep w+1=3*w := by exact_mod_cast odd_step w f
        have ge : (7:ℚ)≤w := by exact_mod_cast lowOdd f
        rw [f,pow_one]; linarith
    have next := ih _ _ (cycle_step hc) hit
    rw [magnitudeCount,magnitudeCount,pow_add,pow_add]
    calc
      _ = ((w:ℚ)*(20/7:ℚ)^(w%2))*(20/7:ℚ)^(magnitudeCount t (magnitudeStep w)) := by ring
      _ ≤ (2*magnitudeStep w)*(20/7:ℚ)^(magnitudeCount t (magnitudeStep w)) :=
        mul_le_mul_of_nonneg_right low (by positivity)
      _ ≤ (2*magnitudeStep c)*(20/7:ℚ)^(magnitudeCount t (magnitudeStep c)) := by linarith only [next]
      _ ≤ ((c:ℚ)*(20/7:ℚ)^(c%2))*(20/7:ℚ)^(magnitudeCount t (magnitudeStep c)) :=
        mul_le_mul_of_nonneg_right high (by positivity)
      _ = _ := by ring

private theorem reject_above (k m t v : ℕ) (hv : 0<v) (above : k≤m) (shadow : 2^t ∣ 3^k*v+5)
    (hit : landing t (3^k*v)=landing t (3^m*v-1))
    (grade : k+oddCount t (3^k*v)=m+oddCount t (3^m*v-1)) : False := by
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le above
  obtain ⟨w,hw⟩ := shadow
  obtain ⟨hi,ph⟩ := complementary t (3^k*v) 5 w hw
  let c := 5*3^d+1
  have pos : 0<3^m*v := by positivity
  have link : (3^m*v-1)+c=2^t*(3^d*w) := by
    calc
      _ = 3^m*v+5*3^d := by dsimp [c]; omega
      _ = (3^k*v+5)*3^d := by rw [eq,pow_add]; ring
      _ = _ := by rw [hw]; ring
  obtain ⟨lo,qh⟩ := complementary t (3^m*v-1) c (3^d*w) link
  rw [ph,qh] at grade
  have e : magnitudeCount t 5=magnitudeCount t c+d := by omega
  rw [e,pow_add,hit] at hi
  have equal : magnitudeEnd t 5=magnitudeEnd t c := by nlinarith only [hi,lo]
  have bound := cost t 5 c (Or.inl rfl) equal
  rw [e,pow_add] at bound
  have le : (c:ℚ)≤5*(20/7:ℚ)^d := by
    have scaled : (c:ℚ)*(20/7:ℚ)^(magnitudeCount t c) ≤
        (5*(20/7:ℚ)^d)*(20/7:ℚ)^(magnitudeCount t c) := by
      convert bound using 1; ring
    exact le_of_mul_le_mul_right scaled (by positivity)
  have small : (20/7:ℚ)^d≤(3:ℚ)^d :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) d
  dsimp only [c] at le
  push_cast at le
  linarith

private theorem after_halves (r t w : ℕ) :
    landing (r+t) (2^r*w)=landing t w ∧ oddCount (r+t) (2^r*w)=oddCount t w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_add,show 2^(r+1)*w=2*(2^r*w) by rw [pow_succ]; ring,landing,oddCount]
    simpa [shortcut] using ih

private theorem even_credit (r t y : ℕ) (rt : r≤t) (dv : 2^r∣y) :
    3^(oddCount t y)*(y+2^r)≤2^t*(landing t y+1) := by
  obtain ⟨w,rfl⟩ := dv
  let s := t-r
  have eq : t=r+s := by dsimp [s]; omega
  have basic : 3^(oddCount s w)*(w+1)≤2^s*(landing s w+1) := by
    rw [Nat.mul_add,Nat.mul_add,affine]
    have b := (offset_bounds s w).2; omega
  obtain ⟨ep,cnt⟩ := after_halves r s w
  rw [eq,ep,cnt,pow_add]
  nlinarith only [Nat.mul_le_mul_left (2^r) basic]

private theorem reject_below (k m t v : ℕ) (ov : v%2=1) (below : m<k) (shadow : 2^t ∣ 3^k*v+5)
    (hit : landing t (3^k*v)=landing t (3^m*v-1))
    (grade : k+oddCount t (3^k*v)=m+oddCount t (3^m*v-1)) : False := by
  let y := 3^m*v-1
  let p := oddCount t (3^k*v)
  let q := oddCount t y
  change k+p=m+q at grade
  have vp : 0<v := by omega
  have pm : 0<3^m*v := by positivity
  have yp : y+1=3^m*v := by dsimp [y]; omega
  have even : y%2=0 := by
    have h := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=m))
    have hprod : (3^m*v)%2=1 := by rw [Nat.mul_mod,h,ov]
    dsimp [y]; omega
  have time : 2≤t := by
    by_contra! bad
    have qt : 0<oddCount t y := by change 0<q; omega
    rcases (show t=0 ∨ t=1 by omega) with e|e <;> simp [e,oddCount,even] at qt
  obtain ⟨w,hw⟩ := shadow
  obtain ⟨ep,cnt⟩ := complementary t (3^k*v) 5 w hw
  let c := magnitudeEnd t 5
  have ge : 5≤c := by
    have cy := cycle_end t 5 (Or.inl rfl)
    change Cycle c at cy; rcases cy with e|e|e <;> omega
  change p=magnitudeCount t 5 at cnt
  have id : 2^t*(landing t (3^k*v)+c)=3^p*(3^k*v+5) := by
    dsimp only [c]; rw [ep,←cnt,hw]; ring
  have lead : 3^p*(3^k*v)=3^q*(3^m*v) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add,show p+k=q+m by omega]
  have force (r : ℕ) (rt : r≤t) (div : 2^r∣y) : 3^q*(2^r-1)<5*3^p := by
    have rpos : 0<2^r := by positivity
    have credit := even_credit r t y rt div
    change 3^q*(y+2^r)≤2^t*(landing t y+1) at credit
    rw [show y+2^r=3^m*v+(2^r-1) by omega,Nat.mul_add] at credit
    have strict : 2^t*(landing t y+1)<2^t*(landing t (3^k*v)+c) := by
      change landing t (3^k*v)=landing t y at hit
      rw [hit]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [id,Nat.mul_add (3^p) (3^k*v) 5,lead] at strict
    omega
  have one := force 1 (by omega) (Nat.dvd_iff_mod_eq_zero.mpr even)
  change 3^q*1<5*3^p at one
  have coeff : 0<3^p := by positivity
  by_cases more : m+2≤k
  · have bound := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show p+2≤q by omega)
    rw [pow_add] at bound; omega
  · have near : k=m+1 := by omega
    have div : (4:ℕ)∣3^k*v+5 := dvd_trans (pow_dvd_pow 2 time) ⟨w,hw⟩
    obtain ⟨j,hj⟩ := div
    rw [near,pow_succ,show 3^m*3*v=3*(3^m*v) by ring] at hj
    have four : 2^2∣y := ⟨y/4,by omega⟩
    have two := force 2 time four
    rw [show q=p+1 by omega,pow_succ] at two; omega

/-- All m and any odd cofactor, with independently chosen clocks a and b. -/
theorem no_cofactor_minus_one {H k v : ℕ} (ov : v%2=1) (hH : 1≤H) (large : 2*H≤k)
    (shadow : 2^H∣3^k*v+5) (m a b : ℕ) (ha : a≤H) (hb : b≤H) :
    landing a (3^k*v)≠landing b (3^m*v-1) := by
  intro meet
  obtain ⟨clk,grade⟩ := rigid (by omega) hH large ha hb meet
  subst b
  have sh := dvd_trans (pow_dvd_pow 2 ha) shadow
  rcases le_or_gt k m with above|below
  · exact reject_above _ _ _ _ (by omega) above sh meet grade
  · exact reject_below _ _ _ _ ov below sh meet grade

theorem no_minus_one_in_window {H k : ℕ} (hH : 1≤H) (large : 2*H≤k)
    (shadow : 2^H∣3^k+5) (m a b : ℕ) (ha : a≤H) (hb : b≤H) :
    landing a (3^k)≠landing b (3^m-1) := by
  simpa only [Nat.mul_one] using no_cofactor_minus_one (v:=1) (by decide)
    hH large (by simpa only [Nat.mul_one] using shadow) m a b ha hb

theorem arbitrary_windows (H K : ℕ) (hH : 4≤H) :
    ∃ k≥K, k%4=3 ∧ ∀ m a b, a≤H → b≤H → landing a (3^k)≠landing b (3^m-1) := by
  obtain ⟨k,large,sh⟩ := large_shadow_exponents (H-3) (max K (2*H))
  rw [show H-3+3=H by omega] at sh
  have ds : (16:ℕ)∣3^k+5 := dvd_trans (pow_dvd_pow 2 hH) sh
  have mod := Nat.mod_eq_zero_of_dvd ds
  have p := ((by decide : 3^4 ≡ 1 [MOD 16]).pow (k/4)).mul_left (3^(k%4))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at p
  change 3^k%16=3^(k%4)%16 at p
  have cls : k%4=3 := by
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with e|e|e|e <;>
      rw [e] at p <;> norm_num at p <;> omega
  exact ⟨k,by omega,cls,fun m a b ha hb =>
    no_minus_one_in_window (by omega) (by omega) sh m a b ha hb⟩

/- A bounded binary power calculation certifies the explicit large residue
without constructing a natural number with trillions of digits. -/
private def modPower : ℕ → ℕ → ℕ → ℕ
  | 0,_,M => 1%M
  | s+1,n,M => ((modPower s (n/2) M)^2*3^(n%2))%M

private theorem modPower_ok (s n M : ℕ) (bound : n<2^s) :
    3^n ≡ modPower s n M [MOD M] := by
  induction s generalizing n with
  | zero =>
    have e : n=0 := by simpa using bound
    simp [e,modPower,Nat.ModEq]
  | succ s ih =>
    have short : n/2<2^s := by rw [pow_succ] at bound; omega
    have rep : 3^n=(3^(n/2))^2*3^(n%2) := by rw [←pow_mul,←pow_add]; congr 1; omega
    change 3^n%M=(((modPower s (n/2) M)^2*3^(n%2))%M)%M
    rw [Nat.mod_mod,rep]
    exact ((ih (n/2) short).pow 2).mul_right (3^(n%2))

private theorem explicit_class (s B P H n : ℕ) (hb : B<2^s) (hp : P<2^s)
    (base : (modPower s B (2^H)+5)%2^H=0) (period : modPower s P (2^H) ≡ 1 [MOD 2^H]) :
    2^H∣3^(B+P*n)+5 := by
  have per := ((modPower_ok s P _ hp).trans period).pow n
  have mul := per.mul_left (3^B)
  rw [←pow_mul,←pow_add,one_pow,Nat.mul_one] at mul
  have b := (modPower_ok s B (2^H) hb).add_right 5
  change (3^B+5)%2^H=(modPower s B (2^H)+5)%2^H at b
  rw [base] at b
  have bb : 3^B+5 ≡ 0 [MOD 2^H] := by simpa [Nat.ModEq] using b
  exact Nat.modEq_zero_iff_dvd.mp ((mul.add_right 5).trans bb)

theorem obstructed_64 (n m a b : ℕ) (ha : a≤64) (hb : b≤64) :
    landing a (3^(2556611305511861515+2^62*n))≠landing b (3^m-1) := by
  have sh := explicit_class 64 2556611305511861515 (2^62) 64 n
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact no_minus_one_in_window (by decide) (by omega) sh m a b ha hb

end CollatzMinusOneObstruction
