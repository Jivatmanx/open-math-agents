import CollatzPowers

/-!
# Completing a prescribed binary prefix of a Collatz neighbor pair

A refinement selects further bits of the original input. The existence of
a successful refinement does not assert that every lift follows it.
-/
namespace CollatzExponentRefinement
open CollatzStrongInduction CollatzPowers

private theorem step_id (n : ℕ) : 2*shortcut n=3^(n%2)*n+n%2 := by
  by_cases e : n%2=0
  · simp [shortcut,e]; omega
  · have o : n%2=1 := by omega
    simp [shortcut,o]; omega

private theorem step_lift (n z : ℕ) : shortcut (n+2*z)=shortcut n+3^(n%2)*z := by
  have h := step_id (n+2*z)
  rw [show (n+2*z)%2=n%2 by omega] at h
  nlinarith only [h,step_id n]

private theorem odd_power (n : ℕ) : (3^n)%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)

private def Works (d : ℕ) (c : ℤ) : Prop :=
  ∀ (p A B : ℕ), (B:ℤ)=3^d*A+c →
    ∃ t z : ℕ, landing t (A+3^p*z)=landing t (B+3^(p+d)*z) ∧
      oddCount t (A+3^p*z)=oddCount t (B+3^(p+d)*z)+d

private theorem choose_step {d d' e f : ℕ} {c c' : ℤ} (he : e≤1) (hf : f≤1)
    (par : c%2=((e:ℤ)+f)%2) (lev : d+f=e+d')
    (upd : 2*c'=3^f*c+(f:ℤ)-3^d'*e) (child : Works d' c') : Works d c := by
  intro p A B relation
  let bit := (A+e)%2
  let x := A+3^p*bit
  let y := B+3^(p+d)*bit
  have xp : x%2=e := by
    dsimp only [x]
    have m : (3^p*bit)%2=bit%2 := by rw [Nat.mul_mod,odd_power]; simp
    rw [Nat.add_mod,m]; dsimp [bit]; omega
  have eq : (y:ℤ)=3^d*(x:ℤ)+c := by
    dsimp [x,y]; rw [relation,pow_add]; ring
  have oddZ : (3^d:ℤ)%2=1 := by exact_mod_cast odd_power d
  have yp : y%2=f := by
    have xx : (x:ℤ)%2=e := by exact_mod_cast xp
    have yy : (y:ℤ)%2=(e+(c%2))%2 := by
      rw [eq,Int.add_emod,Int.mul_emod,oddZ,xx]; simp
    have bound1 : (e:ℤ)≤1 := by exact_mod_cast he
    have bound2 : (f:ℤ)≤1 := by exact_mod_cast hf
    have ypar : (y:ℤ)%2=f := by omega
    exact_mod_cast ypar
  have sx : (2:ℤ)*(shortcut x)=3^e*(x:ℤ)+e := by
    have v := step_id x
    rw [xp] at v
    exact_mod_cast v
  have sy : (2:ℤ)*(shortcut y)=3^f*(y:ℤ)+f := by
    have v := step_id y
    rw [yp] at v
    exact_mod_cast v
  have slopes : (3:ℤ)^f*3^d=3^d'*3^e := by rw [←pow_add,←pow_add]; congr 1; omega
  have next : (shortcut y:ℤ)=3^d'*(shortcut x:ℤ)+c' := by
    rw [eq] at sy
    nlinarith only [sy,upd,congrArg (fun a : ℤ => 3^d'*a) sx,
      congrArg (fun a : ℤ => a*(x:ℤ)) slopes]
  obtain ⟨t,z,meet,grade⟩ := child (p+e) (shortcut x) (shortcut y) next
  have ax : A+3^p*(bit+2*z)=x+2*(3^p*z) := by dsimp [x]; ring
  have byy : B+3^(p+d)*(bit+2*z)=y+2*(3^(p+d)*z) := by dsimp [y]; ring
  have xx : shortcut (x+2*(3^p*z))=shortcut x+3^(p+e)*z := by
    rw [step_lift,xp,pow_add]; ring
  have yy : shortcut (y+2*(3^(p+d)*z))=shortcut y+3^(p+e+d')*z := by
    rw [step_lift,yp,show p+e+d'=p+(d+f) by omega,pow_add 3 p (d+f),pow_add 3 d f,
      pow_add 3 p d]; ring
  have px : (x+2*(3^p*z))%2=e := by omega
  have py : (y+2*(3^(p+d)*z))%2=f := by omega
  refine ⟨t+1,bit+2*z,?_,?_⟩
  · simpa only [ax,byy,landing,xx,yy] using meet
  · rw [ax,byy,oddCount,oddCount,xx,yy,px,py,grade]; omega

private theorem both_even {d : ℕ} {c : ℤ} (h : Works d c) : Works d (2*c) :=
  choose_step (e:=0) (f:=0) (by decide) (by decide) (by omega) (by omega) (by simp) h

private theorem halve_many {d : ℕ} {c : ℤ} (h : Works d c) (s : ℕ) :
    Works d (2^s*c) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    have eq : (2:ℤ)^(s+1)*c=2*(2^s*c) := by rw [pow_succ]; ring
    rw [eq]; exact both_even ih

private theorem down {d : ℕ} (v : ℤ) (h : Works d v) :
    Works (d+1) (2*v+3^d) :=
  choose_step (e:=1) (f:=0) (by decide) (by decide)
    (by have odd : (3^d:ℤ)%2=1 := by exact_mod_cast odd_power d
        omega) (by omega) (by ring) h

private theorem swap0 {c : ℤ} (h : Works 0 c) : Works 0 (-c) := by
  intro p A B eq
  simp only [pow_zero,one_mul] at eq
  obtain ⟨t,z,meet,grade⟩ := h p B A (by simp; omega)
  simp only [Nat.add_zero] at meet grade ⊢
  exact ⟨t,z,meet.symm,grade.symm⟩

private theorem equal_positive (n : ℕ) : Works 0 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n
      intro p A B eq
      have same : B=A := by exact_mod_cast (by simpa using eq : (B:ℤ)=A)
      subst B
      exact ⟨0,0,by simp [landing],by simp [oddCount]⟩
    by_cases even : n%2=0
    · have eq : (n:ℤ)=2*((n/2:ℕ):ℤ) := by exact_mod_cast (show n=2*(n/2) by omega)
      rw [eq]; exact both_even (ih _ (by omega))
    let b := (3*n+1)/2
    have eqb : 3*n+1=2*b := by dsimp [b]; omega
    obtain ⟨s,u,hu,shape⟩ := Nat.exists_eq_two_pow_mul_odd (n:=b) (by omega)
    obtain ⟨v,hv⟩ := hu
    have pos : 0<2^s := by positivity
    have le : u≤2^s*u := by simpa using Nat.mul_le_mul_right u pos
    have small : v<n := by omega
    have low := ih v small
    have one : Works 1 (u:ℤ) := by
      have e : (u:ℤ)=2*(v:ℤ)+3^0 := by exact_mod_cast hv
      rw [e]; exact down _ low
    have lifted : Works 1 (b:ℤ) := by
      have bs : (b:ℤ)=(2:ℤ)^s*(u:ℤ) := by exact_mod_cast shape
      rw [bs]; exact halve_many one s
    apply choose_step (e:=0) (f:=1) (by decide) (by decide) _ (by decide) _ lifted
    · exact_mod_cast (show n%2=(0+1)%2 by omega)
    · have z : (3:ℤ)*n+1=2*(b:ℤ) := by exact_mod_cast eqb
      simp; omega

private theorem equal_all (c : ℤ) : Works 0 c := by
  cases c with
  | ofNat n => exact equal_positive n
  | negSucc n => exact swap0 (equal_positive (n+1))

private theorem works_all (d : ℕ) : ∀ c : ℤ, Works d c := by
  induction d with
  | zero => exact equal_all
  | succ d ih =>
    have nonzero (n : ℕ) : ∀ c : ℤ, c.natAbs=n → c≠0 → Works (d+1) c := by
      induction n using Nat.strong_induction_on with
      | h n prior =>
        intro c size notzero
        by_cases even : c%2=0
        · let v := c/2
          have eq : c=2*v := by dsimp [v]; omega
          have val : c.natAbs=2*v.natAbs := by
            calc
              c.natAbs = (2*v).natAbs := congrArg Int.natAbs eq
              _ = _ := by rw [Int.natAbs_mul]; rfl
          have vn : v≠0 := by intro h; rw [h] at eq; simp_all
          have vp := Int.natAbs_pos.mpr vn
          have child := prior v.natAbs (by omega) v rfl vn
          rw [eq]; exact both_even child
        · have odd : (3^d:ℤ)%2=1 := by exact_mod_cast odd_power d
          let v := (c-3^d)/2
          have eq : c=2*v+3^d := by dsimp [v]; omega
          rw [eq]; exact down _ (ih v)
    intro c
    by_cases cz : c=0
    · subst c
      have odd : ((3:ℤ)^(d+1))%2=1 := by exact_mod_cast odd_power (d+1)
      have big : 1<(3:ℤ)^(d+1) := by
        rw [pow_succ]; have hp : 0<(3:ℤ)^d := by positivity
        omega
      let v : ℤ := (1-3^(d+1))/2
      have eq : 2*v=1-3^(d+1) := by dsimp [v]; omega
      apply choose_step (d':=d+1) (e:=1) (f:=1) (c':=v)
        (by decide) (by decide) (by decide) (by omega) _ (nonzero _ v rfl (by omega))
      simpa using eq
    · exact nonzero _ c rfl cz

/-- Any prescribed original binary prefix admits a refinement on which the
neighboring orbits meet with equal odd counts. -/
theorem complete_prefix (h a : ℕ) :
    ∃ t r, h≤t ∧ r ≡ a [MOD 2^h] ∧ Adjacent t r := by
  let A := landing h a
  let B := landing h (a+1)
  let p := oddCount h a
  let q := oddCount h (a+1)
  have finish (A B p q : ℕ) (pq : p≤q) :
      ∃ t z, landing t (A+3^p*z)=landing t (B+3^q*z) ∧
        p+oddCount t (A+3^p*z)=q+oddCount t (B+3^q*z) := by
    let d := q-p
    let c : ℤ := (B:ℤ)-3^d*A
    obtain ⟨t,z,l,g⟩ := works_all d c p A B (by dsimp only [c]; ring)
    have e : p+d=q := by dsimp [d]; omega
    rw [e] at l g
    exact ⟨t,z,l,by omega⟩
  have both : ∃ t z, landing t (A+3^p*z)=landing t (B+3^q*z) ∧
      p+oddCount t (A+3^p*z)=q+oddCount t (B+3^q*z) := by
    rcases le_total p q with le | le
    · exact finish _ _ _ _ le
    · obtain ⟨t,z,l,g⟩ := finish B A q p le
      exact ⟨t,z,l.symm,g.symm⟩
  obtain ⟨t,z,l,g⟩ := both
  let r := a+2^h*z
  have pair : r+1=(a+1)+2^h*z := by dsimp [r]; omega
  have land (i j n : ℕ) : landing (i+j) n=landing j (landing i n) ∧
      oddCount (i+j) n=oddCount i n+oddCount j (landing i n) := by
    induction i generalizing n with
    | zero => simp [landing,oddCount]
    | succ i ih =>
      obtain ⟨v,w⟩ := ih (shortcut n)
      rw [Nat.succ_add]
      simp only [landing,oddCount,v,w,Nat.add_assoc]
      constructor <;> trivial
  obtain ⟨lx,cx⟩ := land h t r
  obtain ⟨ly,cy⟩ := land h t (r+1)
  rw [pair,landing_cylinder] at ly
  rw [pair,landing_cylinder,count_cylinder] at cy
  dsimp only [r] at lx cx
  rw [landing_cylinder] at lx
  rw [landing_cylinder,count_cylinder] at cx
  refine ⟨h+t,r,by omega,by simp [r,Nat.ModEq],?_⟩
  rw [←pair] at ly cy
  exact ⟨lx.trans (l.trans ly.symm),cx.trans (g.trans cy.symm)⟩

private theorem power_bit (n : ℕ) :
    ∃ u, Odd u ∧ 3^(2^(n+1))=1+2^(n+3)*u := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u+2^(n+2)*u^2,?_,?_⟩
    · obtain ⟨v,hv⟩ := hu
      exact ⟨v+2^(n+1)*u^2,by rw [pow_succ 2 (n+1)]; nlinarith only [hv]⟩
    · rw [pow_succ 2 (n+1),pow_mul 3 (2^(n+1)) 2,he,
        show n+1+3=(n+3)+1 by omega,pow_succ 2 (n+3),pow_succ 2 (n+2)]
      ring

private theorem toggle {x r m u : ℕ} (hu : Odd u) (known : x ≡ r [MOD m]) :
    x ≡ r [MOD 2*m] ∨ x+m*u ≡ r [MOD 2*m] := by
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp known
  by_cases even : v%2=0
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨v/2,?_⟩
    push_cast
    rw [hv]
    have eq : v=2*(v/2) := by omega
    nlinarith only [congrArg (fun z : ℤ => (m:ℤ)*z) eq]
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(v-u)/2,?_⟩
    push_cast
    have odd : (u:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hu
    have eq : v-(u:ℤ)=2*((v-u)/2) := by omega
    nlinarith only [hv,congrArg (fun z : ℤ => (m:ℤ)*z) eq]

private theorem lift_exponent (n d a r : ℕ) (initial : 3^a ≡ r [MOD 2^(n+3)]) :
    ∃ b, b ≡ a [MOD 2^(n+1)] ∧ 3^b ≡ r [MOD 2^(n+3+d)] := by
  induction d with
  | zero => exact ⟨a,Nat.ModEq.refl _,by simpa using initial⟩
  | succ d ih =>
    obtain ⟨b,base,lo⟩ := ih
    obtain ⟨u,hu,hp⟩ := power_bit (n+d)
    have scale : 2^(n+d+3)=2^(n+3+d) := by rw [show n+d+3=n+3+d by omega]
    rw [scale] at hp
    have mod2 : 2^(n+3+(d+1))=2*2^(n+3+d) := by
      rw [show n+3+(d+1)=(n+3+d)+1 by omega,pow_succ]; ring
    rw [mod2]
    rcases toggle (((show Odd (3:ℕ) by decide).pow (n:=b)).mul hu) lo with h | h
    · exact ⟨b,base,h⟩
    · let e := 2^(n+d+1)
      have per : e=2^(n+1)*2^d := by
        dsimp only [e]
        rw [show n+d+1=(n+1)+d by omega,pow_add]
      have next : b+e ≡ b [MOD 2^(n+1)] := by simp [per,Nat.ModEq]
      refine ⟨b+e,next.trans base,?_⟩
      have eq : 3^(b+e)=3^b+2^(n+3+d)*(3^b*u) := by
        dsimp only [e]; rw [pow_add 3 b _,hp]; ring
      rwa [eq]

private theorem adjacent_mod {x y t : ℕ} (h : x ≡ y [MOD 2^t]) :
    Adjacent t x ↔ Adjacent t y := by
  have periodic (n : ℕ) : Adjacent t n ↔ Adjacent t (n%2^t) := by
    calc
      Adjacent t n ↔ Adjacent t (n%2^t+2^t*(n/2^t)) := by rw [Nat.mod_add_div]
      _ ↔ _ := adjacent_on_residue _ _ _
  exact (periodic x).trans (by rw [show x%2^t=y%2^t from h]; exact (periodic y).symm)

/-- Every given dyadic exponent progression contains a full subprogression
with one common finite induction certificate. -/
theorem refine_exponents (n a : ℕ) :
    ∃ d b, b ≡ a [MOD 2^(n+1)] ∧
      ∀ i, Adjacent (n+d+3) (3^(b+2^(n+d+1)*i)) := by
  obtain ⟨t,r,ht,modr,merge⟩ := complete_prefix (n+3) (3^a)
  let d := t-(n+3)
  have et : n+3+d=t := by dsimp [d]; omega
  obtain ⟨b,hb,hr⟩ := lift_exponent n d a r modr.symm
  obtain ⟨u,_,hp⟩ := power_bit (n+d)
  have rate : 3^(2^(n+d+1)) ≡ 1 [MOD 2^(n+d+3)] := by
    rw [hp]; simp [Nat.ModEq]
  have same : n+d+3=t := by omega
  rw [et] at hr
  refine ⟨d,b,hb,?_⟩
  intro i
  have h := Nat.ModEq.mul_left (3^b) (rate.pow i)
  rw [←pow_mul,←pow_add,one_pow,Nat.mul_one,same] at h
  rw [same]
  exact (adjacent_mod (h.trans hr)).mpr merge

/-- The odd factor of an arbitrary exponent modulus can be retained by CRT. -/
theorem refine_arithmetic_progression (a M : ℕ) (positive : 0<M) :
    ∃ b C t, 0<C ∧ 0<t ∧ M ∣ C ∧ b ≡ a [MOD M] ∧
      ∀ i, Adjacent t (3^(b+C*i)) := by
  obtain ⟨s,w,hw,shape⟩ := Nat.exists_eq_two_pow_mul_odd (n:=M) (by omega)
  obtain ⟨d,b,base,merge⟩ := refine_exponents s a
  let P := 2^(s+d+1)
  let C := P*w
  have wp : 0<w := by obtain ⟨l,hl⟩ := hw; omega
  have cp : 0<C := by dsimp only [C,P]; positivity
  have cop : Nat.Coprime 2 w := Nat.coprime_two_left.mpr hw
  have cpw : Nat.Coprime P w := cop.pow_left _
  obtain ⟨v,vb,va⟩ := Nat.chineseRemainder cpw b a
  have ps : 2^s ∣ P := pow_dvd_pow 2 (show s≤s+d+1 by omega)
  have low := (vb.of_dvd ps).trans (base.of_dvd (pow_dvd_pow 2 (Nat.le_succ s)))
  have allM : v ≡ a [MOD M] := by
    rw [shape]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_left s)).mp ⟨low,va⟩
  have factor : M ∣ C := by
    obtain ⟨j,hj⟩ := ps
    refine ⟨j,?_⟩
    change P*w=M*j
    rw [shape,hj]; ring
  have pc : P ∣ C := ⟨w,rfl⟩
  have unchanged (i : ℕ) : v+C*i ≡ v [MOD C] := by simp [Nat.ModEq]
  let e := v+C*(b+1)
  refine ⟨e,C,s+d+3,cp,by omega,factor,((unchanged (b+1)).of_dvd factor).trans allM,?_⟩
  intro i
  have eq : e+C*i=v+C*(b+1+i) := by dsimp only [e]; ring
  have res : e+C*i ≡ b [MOD P] := eq ▸ ((unchanged _).of_dvd pc).trans vb
  have bound : 1*(b+1)≤C*(b+1) := Nat.mul_le_mul_right (b+1) cp
  have larger : b≤e+C*i := by dsimp only [e]; omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' larger).mp res.symm
  rw [show e+C*i=b+P*j by omega]
  exact merge j

theorem power_certificate {a k T P R : ℕ} (ht : 0<T) (hk : 0<k)
    (exp : k%P=a) (period : 3^P ≡ 1 [MOD 2^T]) (source : 3^a ≡ R [MOD 2^T])
    (merge : Adjacent T R) : Good (3^(k-1)) → Good (3^k) := by
  have repr : k%P+P*(k/P)=k := Nat.mod_add_div k P
  have modk := Nat.ModEq.mul_left (3^(k%P)) (period.pow (k/P))
  rw [←pow_mul,←pow_add,repr,one_pow,Nat.mul_one,exp] at modk
  have powerClass := modk.trans source
  have adj := (adjacent_mod powerClass).mpr merge
  cases k with
  | zero => omega
  | succ k =>
    cases T with
    | zero => omega
    | succ t =>
      intro known
      have l := ((adjacent_iff k t).mp adj).1
      exact (landing_good _ _).mpr (l ▸ (landing_good _ _).mp known)

local instance decidableAdjacent (t x : ℕ) : Decidable (Adjacent t x) := by
  unfold Adjacent
  infer_instance

set_option exponentiation.threshold 8192 in
theorem eight_classes {k : ℕ} (hk : 0<k)
    (h : k%256=240 ∨ k%128=121 ∨ k%2048=626 ∨ k%512=443 ∨
         k%64=20 ∨ k%512=469 ∨ k%256=198 ∨ k%256=151) :
    Good (3^(k-1)) → Good (3^k) := by
  rcases h with h | h | h | h | h | h | h | h
  · exact power_certificate (T:=10) (R:=193) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=9) (R:=291) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=13) (R:=4297) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=11) (R:=315) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=8) (R:=145) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=11) (R:=947) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=10) (R:=473) (by decide) hk h (by decide) (by decide) (by decide)
  · exact power_certificate (T:=10) (R:=587) (by decide) hk h (by decide) (by decide) (by decide)

end CollatzExponentRefinement
