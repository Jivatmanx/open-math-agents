import CollatzRunVisitors

/-! A positive elapsed-time certificate from a checkpoint, and long intervals
with no proper odd-run visitor even among certified, above-cutoff starts. -/
namespace CollatzCrossingRuns
open CollatzStrongInduction CollatzExactDepth CollatzLatePowers CollatzBalancedDeadline
open CollatzRunVisitors CollatzTriplingCertificate CollatzPostRise

set_option autoImplicit false
set_option maxHeartbeats 2000000

def Candidate (e y : ℕ) := ∃ l d u : ℕ, 0<l ∧ 0<u ∧
  2^d*y+1=3^l*u ∧ (2^l*u)%9=4 ∧ 2^l*u<2^e

theorem ancestor (l d y u : ℕ) (up : 0<u) (rep : 2^d*y+1=3^l*u) :
    landing (l+d) (2^l*u-1)=y := by
  rw [(clocks l d _).1,(CollatzMersenneShadow.climb l u up).1,←rep,
    Nat.add_sub_cancel,(halves d y).1]

/-- All strict inverse edges can be enumerated before recursing: d < l
and 2^l ≤ y. Every recursive state is a smaller positive integer. -/
theorem descending_bounds (l d y u : ℕ) (up : 0<u) (pl : 0<l)
    (rep : 2^d*y+1=3^l*u) (decreases : 2^l*u-1<y) : d<l ∧ 2^l≤y := by
  have pp : 0<2^l*u := by positivity
  have small : 2^l*u≤y := by omega
  have one := Nat.mul_le_mul_left (2^l) (show 1≤u by omega)
  refine ⟨?_,by omega⟩
  by_contra! le
  have cmp := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le)
  have big := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : 3<4) (by omega : l≠0)) up
  have sq : (4:ℕ)^l=2^l*2^l := by rw [←pow_add,show l+l=2*l by omega,pow_mul]; rfl
  rw [sq,Nat.mul_assoc] at big
  have bound := Nat.mul_le_mul_left (2^l) small
  omega

theorem elapsed (W Y g t : ℕ) (pos : 2<Y) (endp : landing g W=Y) (first : FirstHit W t) :
    g<t ∧ FirstHit Y (t-g) := by
  have lt := before_root first (show 2<landing g W by rwa [endp])
  have v := (clocks g (t-g) W).1
  rw [show g+(t-g)=t by omega,endp,first.1] at v
  refine ⟨lt,v.symm,?_⟩
  intro i fit one
  apply first.2 (g+i) (by omega)
  rw [(clocks g i W).1,endp,one]

/-- A cutoff ancestor certifies an actual deadline counted from Y, even
if it was ineligible for tripling. Compute t from the known ancestor. -/
theorem local_deadline (q l d y u : ℕ) (prior : Prior q) (up : 0<u) (pl : 0<l) (big : 2<y)
    (rep : 2^d*y+1=3^l*u) (cut : 128*(2^l*u-1)<q) :
    ∃ t, FirstHit (2^l*u-1) t ∧ l+d<t ∧ FirstHit y (t-(l+d)) := by
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤l by omega)
  have v := Nat.mul_le_mul_right u p
  change 2*u≤2^l*u at v
  have good := below_least prior (show 0<2^l*u-1 by omega) cut
  obtain ⟨t,f⟩ := good_first good
  exact ⟨t,f,elapsed _ _ _ _ big (ancestor _ _ _ _ up rep) f⟩

private theorem finite_times (N : ℕ) (all : ∀ n, 0<n → n≤N → Good n) :
    ∃ D : ℕ, ∀ n, 0<n → n≤N → ∃ t≤D, FirstHit n t := by
  induction N with
  | zero => exact ⟨0,fun n p h => by omega⟩
  | succ N ih =>
    obtain ⟨d,prev⟩ := ih (fun n p h => all n p (by omega))
    obtain ⟨u,fu⟩ := good_first (all (N+1) (by omega) (le_refl _))
    refine ⟨max d u,?_⟩
    intro n p h
    by_cases le : n≤N
    · obtain ⟨t,lt,ft⟩ := prev n p le
      exact ⟨t,lt.trans (le_max_left _ _),ft⟩
    · have eq : n=N+1 := by omega
      exact ⟨u,le_max_right _ _,eq.symm ▸ fu⟩

/-- For the whole strip certified by the sharp 432-class bound the elapsed
deadline is computable before inspecting the crossing: take the largest
first-hit clock in the finite, already proved convergent range. -/
theorem sharp_band_deadline (q N : ℕ) (prior : Prior q) (cap : 9031*N<79*q) :
    ∃ D : ℕ, ∀ n, 0<n → n≤N → ∃ t≤D, FirstHit n t := by
  apply finite_times
  exact sharp_cutoff N (fun b small cls => prior b (by omega) cls)

private theorem four_at (k : ℕ) : ∃ z : ℕ, 4^(3^k)=1+3^(k+1)*z ∧ z%3=1 := by
  cases k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k =>
    obtain ⟨h,tag,_,_⟩ := unit_spec (k+1) (by omega)
    rw [show E (k+1)-2=2*3^(k+1) by dsimp only [E]; omega,pow_mul] at h
    exact ⟨U (k+1),h,by omega⟩

private theorem geometric (n D c : ℕ) (modD : D%3=0) (unit : c%3=1) :
    ∃ z : ℕ, (1+D*c)^n=1+D*z ∧ z ≡ n [MOD 3] := by
  induction n with
  | zero => exact ⟨0,by simp,Nat.ModEq.refl _⟩
  | succ n ih =>
    obtain ⟨z,eq,rz⟩ := ih
    refine ⟨z+c+D*(z*c),by rw [pow_succ,eq]; ring,?_⟩
    have zero : D*(z*c) ≡ 0 [MOD 3] :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero modD) _)
    have u : c ≡ 1 [MOD 3] := unit
    simpa only [Nat.add_zero] using (rz.add u).add zero

private theorem four_factor (k w : ℕ) (unit : ¬3∣w) :
    ∃ z : ℕ, 4^(3^k*w)=1+3^(k+1)*z ∧ z%3≠0 := by
  obtain ⟨c,base,mod⟩ := four_at k
  have div : 3∣3^(k+1) := dvd_pow_self _ (by omega)
  obtain ⟨z,h,zm⟩ := geometric w (3^(k+1)) c (Nat.mod_eq_zero_of_dvd div) mod
  refine ⟨z,by rw [pow_mul,base,h],?_⟩
  change z%3=w%3 at zm
  exact fun zero => unit (Nat.dvd_of_mod_eq_zero (zm.symm.trans zero))

/-- If the checkpoint is close to -1 modulo a deep power of 3, then every
positive d allowed by the binary size bound has only a small ternary valuation. -/
private theorem ternary_bound (H d y l u : ℕ) (dp : 0<d) (height : d<3^(H+2))
    (anchor : 3^(H+3)∣y+1) (rep : 2^d*y+1=3^l*u) : 3^l≤3*d := by
  obtain ⟨k,w,wunit,dshape⟩ := Nat.exists_eq_pow_mul_and_not_dvd dp.ne' 3 (by decide)
  have wp : 0<w := by
    by_contra! neg
    exact wunit (by rw [show w=0 by omega]; exact dvd_zero _)
  have kd : 3^k≤d := by
    have h := Nat.mul_le_mul_left (3^k) (show 1≤w by omega)
    simpa only [Nat.mul_one,←dshape] using h
  have kfit : k<H+2 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) bad
    omega
  obtain ⟨z,form,zu⟩ := four_factor k w wunit
  rw [←dshape] at form
  have le : l≤k+1 := by
    by_contra! bad
    let P := 3^(k+2)
    have left : P∣2^d*(y+1) := dvd_mul_of_dvd_right (dvd_trans
      (pow_dvd_pow 3 (show k+2≤H+3 by omega)) anchor) _
    have right : P∣2^d*y+1 := by
      rw [rep]; exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (show k+2≤l by omega)) _
    have sub : P∣2^d-1 := by
      have h := Nat.dvd_sub left right
      rwa [Nat.mul_add,Nat.mul_one,show 2^d*y+2^d-(2^d*y+1)=2^d-1 by omega] at h
    obtain ⟨v,eq⟩ := sub
    have pos : 0<2^d := by positivity
    have pow2 : 2^d=1+P*v := by omega
    have pow4 : 4^d=1+P*(2*v+P*v^2) := by
      rw [show (4:ℕ)^d=(2^d)^2 by rw [←pow_mul,Nat.mul_comm d 2,pow_mul]; rfl,pow2]; ring
    let b := 2*v+P*v^2
    change 4^d=1+P*b at pow4
    have coeff : 3^(k+1)*z=P*b := by omega
    have eqz : z=3*b := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(k+1)) (by
      rw [coeff]; dsimp only [P]; rw [pow_succ 3 (k+1)]; ring)
    omega
  have cmp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) le
  rw [pow_succ] at cmp; omega

private theorem small_residues : ∀ d : Fin 14, ∀ l : Fin 4, ∀ v : Fin 81,
    0<d.val → 0<l.val → (2^d.val*80+1)%81=(3^l.val*v.val)%81 → (2^l.val*v.val)%9≠4 := by
  decide +kernel

private theorem exponential_tail (d : ℕ) (large : 14≤d) : 1152*d≤2^d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le large
  induction n with
  | zero => decide
  | succ n ih => rw [show 14+(n+1)=(14+n)+1 by omega,pow_succ]; omega

private theorem forbid_positive (H e q y l d u : ℕ) (posH : 1≤H) (ef : e=2+2*3^H)
    (qf : 3*q+1=2^e) (above : q≤128*y) (anch : 3^(H+3)∣y+1)
    (dp : 0<d) (lp : 0<l) (up : 0<u) (yp : 0<y) (rep : 2^d*y+1=3^l*u)
    (tag : (2^l*u)%9=4) (size : 2^l*u<2^e) : False := by
  have upper := (finite_search e l d y u up rep size).2
  have dt : d<2*e := by
    by_contra! bad
    have m := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    rw [pow_mul] at m
    change 4^e≤2^d at m
    have b := Nat.pow_le_pow_left (by decide : 3≤4) e
    have lo := Nat.mul_le_mul_left (2^d) (show 1≤y by omega)
    omega
  have dh : d<3^(H+2) := by
    rw [pow_add 3 H 2]
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) posH
    omega
  have low := ternary_bound H d y l u dp dh anch rep
  by_cases short : d<14
  · have ls : l<4 := by
      by_contra! bad
      have v := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) bad; omega
    have div81 : 81∣y+1 := dvd_trans (pow_dvd_pow 3 (show 4≤H+3 by omega)) anch
    have ym : y%81=80 := by omega
    have mod9 : (u%81)%9=u%9 := by omega
    let D : Fin 14 := ⟨d,short⟩
    let E : Fin 4 := ⟨l,ls⟩
    let U : Fin 81 := ⟨u%81,Nat.mod_lt _ (by decide)⟩
    have residue : (2^d*80+1)%81=(3^l*(u%81))%81 := by
      rw [Nat.mul_mod_mod,←rep]
      exact (((Nat.ModEq.refl (2^d)).mul (show 80 ≡ y [MOD 81] from ym.symm)).add_right 1)
    have would : (2^l*(u%81))%9=4 := by
      calc _ = (2^l*u)%9 := (Nat.ModEq.refl (2^l)).mul (show u%81 ≡ u [MOD 9] from mod9)
           _ = _ := tag
    exact small_residues D E U dp lp residue would
  · have exponential := exponential_tail d (by omega)
    have mul := Nat.mul_le_mul_right y exponential
    have cp := Nat.mul_le_mul_right (384*y) low
    have ue : 384*y<u := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^l)
      nlinarith only [mul,cp,rep]
    have lim := Nat.mul_le_mul_right u (Nat.one_le_two_pow (n:=l))
    omega

/-- Along a long actual odd run, changing the target clock leaves the d=0
eligibility tag unchanged, and every d>0 is excluded by residue or size. -/
theorem blind_window (H e q J m v : ℕ) (hh : 1≤H) (ef : e=2+2*3^H)
    (qf : 3*q+1=2^e) (deep : H+3≤m) (vp : 0<v) (vunit : v%3≠0)
    (fail : (2^(J+m)*v)%9≠4) (outside : q≤128*(2^J*(3^m*v)-1)) :
    ∀ i≤J, let y := landing i (2^J*(3^m*v)-1)
      q≤128*y ∧ ¬Candidate e y := by
  intro i fit y
  let w := 2^(J-i)*v
  have split : 2^i*(w*3^m)=2^J*(3^m*v) := by
    dsimp only [w]
    rw [show 2^i*(2^(J-i)*v*3^m)=(2^i*2^(J-i))*(3^m*v) by ring,
      ←pow_add,show i+(J-i)=J by omega]
  have wp : 0<w := by dsimp only [w]; positivity
  have initial := (CollatzMersenneShadow.climb i (w*3^m) (by positivity)).1
  rw [split] at initial
  change y=3^i*(w*3^m)-1 at initial
  have positive : 0<3^i*(w*3^m) := by positivity
  have form : y+1=3^(m+i)*w := by rw [initial,Nat.sub_add_cancel positive,pow_add]; ring
  have lower := Nat.mul_le_mul_right (w*3^m) (Nat.pow_le_pow_left (by decide : 2≤3) i)
  rw [split] at lower
  have above : q≤128*y := by omega
  have yp : 0<y := by
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤e by omega)
    omega
  refine ⟨above,?_⟩
  rintro ⟨l,d,u,lp,up,rep,tag,size⟩
  cases d with
  | zero =>
    simp only [pow_zero,Nat.one_mul] at rep
    have uunit : u%3≠0 := by
      intro z
      have dv : 3∣2^l*u := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _; omega
    have wunit : w%3≠0 := by
      dsimp only [w]
      have co := (by decide : Nat.Coprime 3 2).pow_right (J-i)
      intro z
      have div := Nat.dvd_of_mod_eq_zero z
      have bad := co.dvd_of_dvd_mul_left div
      omega
    have aligned := rep.symm.trans form
    have same := exact_exponent uunit wunit aligned
    rw [same] at aligned tag
    have uw := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(m+i)) aligned
    rw [uw] at tag
    dsimp only [w] at tag
    rw [←Nat.mul_assoc,←pow_add,show m+i+(J-i)=J+m by omega] at tag
    exact fail tag
  | succ d =>
    have anchor : 3^(H+3)∣y+1 := by
      rw [form]; exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    exact forbid_positive H e q y l (d+1) u hh ef qf above anchor (by omega) lp up yp rep tag size

private theorem choose_band (q D s : ℕ) (dp : 0<D) (space : 21120*D<q)
    (sl : 1≤s) (sh : s≤2) :
    ∃ v : ℕ, 0<v ∧ v%9=s ∧ q≤128*(D*v-1) ∧ 120*(D*v-1)<q := by
  let g := q/(1152*D)
  let v := 9*(g+1)+s
  have sum := Nat.mod_add_div q (1152*D)
  have small := Nat.mod_lt q (show 0<1152*D by positivity)
  change q%(1152*D)+(1152*D)*g=q at sum
  rw [show (1152*D)*g=1152*(D*g) by ring] at sum
  have rep : D*v=9*(D*g)+9*D+D*s := by dsimp only [v]; ring
  have low := Nat.mul_le_mul_left D sl
  have high := Nat.mul_le_mul_left D sh
  refine ⟨v,by dsimp only [v]; omega,by dsimp only [v]; omega,?_,?_⟩ <;> omega

/-- There are certified positive units just above the direct cutoff, for
every H >= 11, with no proper run visitor anywhere in the next e-2H-22
steps. These are checkpoints, not asserted to be actual score crossings. -/
theorem narrow_family (H e q : ℕ) (large : 11≤H) (ef : e=2+2*3^H)
    (qf : 3*q+1=2^e) (prior : Prior q) :
    let J := e-2*H-22
    let m := H+3
    ∃ v : ℕ, let Y := 2^J*(3^m*v)-1
      let W := 2^(J+m)*v-1
      q≤128*Y ∧ 120*Y<q ∧ 128*W<q ∧
      (∀ i≤J, q≤128*landing i Y ∧ ¬Candidate e (landing i Y)) ∧
      ∃ t, FirstHit W t ∧ m<t ∧ FirstHit Y (t-m) := by
  intro J m
  let D := 2^J*3^m
  have linear (n : ℕ) : 2*n+1≤3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have lin := linear H
  have ex : 22+J+2*H=e := by dsimp only [J]; omega
  have size : 2^22*D≤27*2^e := by
    have comp := Nat.mul_le_mul_left (2^22*2^J*27) (Nat.pow_le_pow_left (by decide : 3≤4) H)
    have drep : D=2^J*(3^H*27) := by dsimp only [D,m]; rw [pow_add]; rfl
    have erep : 2^e=(2^22*2^J)*4^H := by
      conv_lhs => rw [←ex,pow_add 2 (22+J),pow_add 2 22,pow_mul 2 2 H]
      rfl
    rw [drep,erep]; nlinarith only [comp]
  have dp : 0<D := by dsimp only [D]; positivity
  have space : 21120*D<q := by omega
  let s := if 2^(J+m)%9=4 then 2 else 1
  have opts : s=1 ∨ s=2 := by dsimp only [s]; split <;> simp
  obtain ⟨v,vp,vm,lo,hi⟩ := choose_band q D s dp space (by omega) (by omega)
  have vu : v%3≠0 := by omega
  have fail : (2^(J+m)*v)%9≠4 := by
    rw [Nat.mul_mod,vm]; dsimp only [s]
    split_ifs with same
    · rw [same]; decide
    · simpa using same
  let Y := 2^J*(3^m*v)-1
  let W := 2^(J+m)*v-1
  have yform : D*v-1=Y := by dsimp only [D,Y]; rw [Nat.mul_assoc]
  rw [yform] at lo hi
  have gap := blind_window H e q J m v (by omega) ef qf (le_refl _) vp vu fail lo
  have root : 2^(J+m)*v=2^m*(2^J*v) := by rw [pow_add]; ring
  have corepos : 0<2^J*v := by positivity
  have ystart : 0<2^J*(3^m*v) := by positivity
  have wstart : 0<2^(J+m)*v := by positivity
  have yplus : Y+1=3^m*(2^J*v) := by dsimp only [Y]; rw [Nat.sub_add_cancel ystart]; ring
  have wplus : W+1=2^m*(2^J*v) := by dsimp only [W]; rw [Nat.sub_add_cancel wstart,root]
  have mp : 0<m := by dsimp only [m]; omega
  have ratio : 3*2^m≤2*3^m := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    rw [hn,pow_succ 2,pow_succ 3]
    nlinarith only [Nat.pow_le_pow_left (by decide : 2≤3) n]
  have wt := Nat.mul_le_mul_right (2^J*v) ratio
  have linearSize : 3*(W+1)≤2*(Y+1) := by rw [wplus,yplus]; nlinarith only [wt]
  have cut : 128*W<q := by omega
  have yp : 2<Y := by omega
  have raw := local_deadline q m 0 Y (2^J*v) prior corepos mp yp (by simpa using yplus) (by
    rw [←root]; exact cut)
  refine ⟨v,lo,hi,cut,gap,?_⟩
  simpa only [Nat.add_zero,←root] using raw

end CollatzCrossingRuns
