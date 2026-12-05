import CollatzInitialLevel

/-! Arbitrarily long OOE words on actual normalized obstruction-family
starts. No assertion places these words after the catalogue maximum. -/
namespace CollatzActualMixed
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue CollatzRunVisitors
open CollatzFirstCrossing CollatzInitialLevel

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem nine_bit (s : ℕ) : ∃ w : ℕ, Odd w ∧ 9^(2^s)=1+2^(s+3)*w := by
  induction s with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ s ih =>
    obtain ⟨w,ow,eq⟩ := ih
    refine ⟨w+2^(s+2)*w^2,?_,?_⟩
    · obtain ⟨v,h⟩ := ow
      exact ⟨v+2^(s+1)*w^2,by rw [pow_succ 2 (s+1)]; nlinarith only [h]⟩
    · rw [pow_succ 2 s,pow_mul 9 (2^s) 2,eq,
        show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3),pow_succ 2 (s+2)]
      ring

private theorem nine_multiple (s n : ℕ) :
    ∃ v : ℕ, 9^(2^s*n)=1+2^(s+3)*v ∧ v%2=n%2 := by
  obtain ⟨w,ow,per⟩ := nine_bit s
  have wm := Nat.odd_iff.mp ow
  induction n with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨v,eq,vm⟩ := ih
    refine ⟨v+w+2^(s+3)*(v*w),by rw [Nat.mul_succ,pow_add,eq,per]; ring,?_⟩
    have d : 2∣2^(s+3)*(v*w) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    omega

private theorem next_bit (s h : ℕ) :
    ∃ w : ℕ, Odd w ∧ X (3^(h+2^(s+1))+1)=X (3^h+1)+2^(s+3)*w := by
  obtain ⟨w,ow,e⟩ := nine_bit s
  have id : 3^(2^(s+1))=9^(2^s) := by
    rw [show 2^(s+1)=2*2^s by rw [pow_succ]; ring,pow_mul]; rfl
  let k := 3^h+1
  let d := 3^h*w
  have od : Odd d := ((by decide : Odd (3:ℕ)).pow).mul ow
  have delta : 3^(h+2^(s+1))+1=k+2^(s+3)*d := by
    rw [pow_add 3 h,id,e]; dsimp only [k,d]; ring
  obtain ⟨v,per,vp⟩ := nine_multiple (s+3) d
  have vo : Odd v := Nat.odd_iff.mpr (vp.trans (Nat.odd_iff.mp od))
  have hi := native_form (3^(h+2^(s+1))+1)
  conv_rhs at hi => rw [delta,pow_add 9 k,per,
    show s+3+3=(s+3)+3 by omega,pow_add 2 (s+3) 3]
  have low := native_form k
  refine ⟨9^k*v,((by decide : Odd (9:ℕ)).pow).mul vo,?_⟩
  change X (3^(h+2^(s+1))+1)=X k+2^(s+3)*(9^k*v)
  nlinarith only [hi,low]

private theorem lift (s minimum : ℕ) :
    ∃ H≥minimum, ∃ v : ℕ, X (3^H+1)+20=2^(s+3)*v := by
  induction s with
  | zero =>
    let H := 2*minimum+1
    have nine := (by decide : 3^2 ≡ 1 [MOD 8]).pow minimum
    have mod : 3^H%8=3 := by
      dsimp only [H]; rw [pow_succ,pow_mul]
      simpa only [Nat.ModEq,one_pow,one_mul] using nine.mul_right 3
    have bit := first_digit (3^H+1)
    refine ⟨H,by dsimp only [H]; omega,(X (3^H+1)+20)/8,by omega⟩
  | succ s ih =>
    obtain ⟨H,large,v,rep⟩ := ih
    by_cases even : v%2=0
    · refine ⟨H,large,v/2,?_⟩
      rw [show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3)]
      nlinarith only [rep,congrArg (fun x : ℕ => 2^(s+3)*x) (show 2*(v/2)=v by omega)]
    · obtain ⟨w,ow,eq⟩ := next_bit s H
      refine ⟨H+2^(s+1),large.trans (Nat.le_add_right H _),(v+w)/2,?_⟩
      have odd := Nat.odd_iff.mp ow
      rw [eq,show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3)]
      nlinarith only [rep,congrArg (fun z : ℕ => 2^(s+3)*z) (show 2*((v+w)/2)=v+w by omega)]

/-- After its two forced halvings, each chosen actual start follows n
turns of the signed -5 cycle. A turn is two odds and one even. -/
theorem mixed_family (n minimum : ℕ) (pos : 1≤n) :
    ∃ H≥minimum, ∃ v : ℕ, let x := X (3^H+1)
      x+20=2^(3*n+2)*v ∧
      landing 2 x+5=2^(3*n)*v ∧
      landing (2+3*n) x+5=9^n*v ∧ oddCount (2+3*n) x=2*n := by
  obtain ⟨H,large,v,id⟩ := lift (3*n-1) minimum
  rw [show 3*n-1+3=3*n+2 by omega] at id
  let x := X (3^H+1)
  let z := 2^(3*n)*v-5
  change x+20=2^(3*n+2)*v at id
  have start : x+20=4*(2^(3*n)*v) := by rw [id,pow_add 2 (3*n) 2]; ring
  have shape : x=2^2*z := by dsimp only [z]; omega
  have ez : z+5=2^(3*n)*v := by dsimp only [z]; omega
  have pre := halves 2 z
  rw [←shape] at pre
  obtain ⟨endp,count⟩ := high_prefix n z v ez
  have done := clocks 2 (3*n) x
  rw [pre.1,pre.2,Nat.zero_add] at done
  refine ⟨H,large,v,id,pre.1 ▸ ez,?_,done.2.trans count⟩
  change landing (2+3*n) x+5=9^n*v
  rw [done.1]; exact endp

/-- With at most e/3 raw target steps, an all-odd then all-even proper
visitor is impossible. This is a convenient integer corollary of the
stronger even-departure bound. -/
theorem no_run_early (e a : ℕ) (early : 3*a≤e) :
    ¬CollatzCrossingRuns.Candidate e (landing a (3^e-1)) := by
  rintro ⟨l,d,u,pl,pu,rep,tag,fit⟩
  have unit : u%3≠0 := by
    intro eq
    have div : 3∣2^l*u := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero eq) _; omega
  let p := oddCount a (3^e-1)
  obtain ⟨_,ternary,scale⟩ := CollatzVisitorClocks.pure_even_clock a e l d u pu unit fit rep
  change 3^l<3^p*2^(a-p) at ternary
  change 2^l*3^(e+p)<2^(a+e)*3^l at scale
  have pa : p≤a := odds_le _ _
  have lp : l≤a := by
    have h := Nat.mul_le_mul_left (3^p) (Nat.pow_le_pow_left (by decide : 2≤3) (a-p))
    rw [←pow_add,show p+(a-p)=a by omega] at h
    by_contra! bad
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) bad.le)) (ternary.trans_le h)
  obtain ⟨k,ke⟩ := Nat.exists_eq_add_of_le early
  have dominance : 2^e*3^a≤3^e := calc
    _ = 24^a*2^k := by rw [ke,pow_add,pow_mul,show (24:ℕ)^a=(8*3)^a by rfl,mul_pow]; ring
    _ ≤ 27^a*3^k := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 24≤27) a)
      (Nat.pow_le_pow_left (by decide : 2≤3) k)
    _ = _ := by rw [ke,pow_add,pow_mul]; rfl
  have small : 2^a*3^l≤3^a*2^l := by
    obtain ⟨j,je⟩ := Nat.exists_eq_add_of_le lp
    rw [je,pow_add,pow_add]
    nlinarith only [Nat.mul_le_mul_left (2^l*3^l) (Nat.pow_le_pow_left (by decide : 2≤3) j)]
  have pos := Nat.mul_le_mul_left (3^e) (show 1≤3^p by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [pow_add 3 e,pow_add 2 a] at scale
  nlinarith only [scale,Nat.mul_le_mul_left (2^e) small,
    Nat.mul_le_mul_right (2^l) dominance,Nat.mul_le_mul_left (2^l) pos]

/-- After the two halving steps, 6d mixed cycles more than double the
state d times. Every state in this prefix avoids proper run visitors. -/
theorem growing_actual (d minimum : ℕ) (pos : 0<d) :
    ∃ H≥minimum, let K := 3^H+1
    let x := X K
    2^d*landing 2 x<landing (2+18*d) x ∧ oddCount (2+18*d) x=12*d ∧
      ∀ s≤2+18*d, ¬CollatzCrossingRuns.Candidate (2*K) (landing s x) := by
  obtain ⟨H,large,v,shape,low,high,count⟩ := mixed_family (6*d) (max minimum (54*d+15)) (by omega)
  let K := 3^H+1
  let x := X K
  change x+20=2^(3*(6*d)+2)*v at shape
  change landing 2 x+5=2^(3*(6*d))*v at low
  change landing (2+3*(6*d)) x+5=9^(6*d)*v at high
  change oddCount (2+3*(6*d)) x=2*(6*d) at count
  rw [show 3*(6*d)=18*d by ring] at low high count
  have vp : 0<v := by
    by_contra! bad
    rw [show v=0 by omega,Nat.mul_zero] at shape; omega
  have inc := Nat.pow_lt_pow_left (by decide +kernel : 2*2^18<9^6) pos.ne'
  rw [mul_pow,←pow_mul,←pow_mul] at inc
  have growth := Nat.mul_lt_mul_of_pos_right inc vp
  have first := congrArg (fun z : ℕ => 2^d*z) low
  have powpos := Nat.one_le_two_pow (n:=d)
  refine ⟨H,(le_max_left _ _).trans large,by nlinarith only [growth,first,high,powpos],?_,?_⟩
  · change oddCount (2+18*d) x=12*d
    omega
  intro s bound
  have linear (h : ℕ) : h≤3^h := by
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ]; have p : 0<3^h := by positivity
                   omega
  have h := linear H
  have fit : 3*(3+s)≤2*K := by
    dsimp only [K]; have z := (le_max_right minimum (54*d+15)).trans large; omega
  have bad := no_run_early (2*K) (3+s) fit
  have native := native_form K
  change 8*x+1=9^K at native
  have rep : 3^(2*K)-1=2^3*x := by rw [pow_mul]; change 9^K-1=8*x; omega
  rw [(clocks 3 s _).1,rep,(halves 3 x).1] at bad
  exact bad

end CollatzActualMixed
