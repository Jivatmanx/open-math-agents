import CollatzStrongInduction

/-! An eligible shorter lower witness for the whole progression 32t+12.
All identities are about positive inputs and the shortcut Collatz map. -/
namespace CollatzTwelveWitness
open CollatzStrongInduction

def K (t : ℕ) := 32*t+12
def L (t : ℕ) := 48*t+19
def P (n : ℕ) := 9*n+2
def alt (t : ℕ) := 3^(K t-3)-2
def c (t : ℕ) := (3^(K t+2)+7)/128
def v (t : ℕ) := (2^(48*t+14)-1)/3
def u (t : ℕ) := 32*v t
def z (t : ℕ) := 2^(2*K t-1)

private theorem compose (a b n : ℕ) : landing (a+b) n=landing b (landing a n) := by
  induction a generalizing n with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut n)

private theorem halves (t n : ℕ) : landing t (2^t*n)=n := by
  induction t generalizing n with
  | zero => simp [landing]
  | succ t ih =>
    rw [pow_succ,show 2^t*2*n=2*(2^t*n) by ring,landing]
    simpa [shortcut] using ih n

private theorem lifted (t r b p n : ℕ) (hit : landing t r=b) (odds : oddCount t r=p) :
    landing t (r+2^t*n)=b+3^p*n := by rw [landing_cylinder,hit,odds]

private theorem source (t : ℕ) : ∃ n : ℕ, 3^(32*t+9)=99+128*n := by
  have a := ((by decide : 3^32 ≡ 1 [MOD 128]).pow t).mul_right (3^9)
  have e : 3^(32*t+9) ≡ 99 [MOD 128] := by
    rw [pow_add,pow_mul]
    exact (by simpa only [one_pow,one_mul] using a :
      (3^32)^t*3^9 ≡ 3^9 [MOD 128]).trans (by decide)
  change 3^(32*t+9)%128=99%128 at e
  have rep := Nat.mod_add_div (3^(32*t+9)) 128
  exact ⟨3^(32*t+9)/128,by omega⟩

theorem seven_steps (t : ℕ) :
    landing 7 (3^(K t))=c t ∧ landing 7 (alt t)=c t ∧
    landing 7 (3^(K t-1))=9*c t+2 := by
  obtain ⟨n,en⟩ := source t
  have high : 3^(K t)=27*(99+128*n) := by
    rw [show K t=(32*t+9)+3 by unfold K; omega,pow_add,en]; ring
  have low : 3^(K t-1)=9*(99+128*n) := by
    rw [show K t-1=(32*t+9)+2 by unfold K; omega,pow_add,en]; ring
  have x : alt t=97+128*n := by
    unfold alt; rw [show K t-3=32*t+9 by unfold K; omega,en]; omega
  have y : c t=188+243*n := by unfold c; rw [pow_add,high]; omega
  have a := lifted 7 113 8 2 (20+27*n) (by decide) (by decide)
  have b := lifted 7 97 188 5 n (by decide) (by decide)
  have d := lifted 7 123 236 5 (6+9*n) (by decide) (by decide)
  rw [high,low,x,y]
  constructor
  · convert a using 1 <;> ring_nf
  exact ⟨b,by convert d using 1 <;> ring_nf⟩

theorem five_steps (t : ℕ) :
    landing 5 (3^(K t-1)-7)=landing 5 (alt t) := by
  obtain ⟨n,en⟩ := source t
  have y : 3^(K t-1)-7=20+2^5*(27+36*n) := by
    rw [show K t-1=(32*t+9)+2 by unfold K; omega,pow_add,en]; omega
  have x : alt t=1+2^5*(3+4*n) := by
    unfold alt; rw [show K t-3=32*t+9 by unfold K; omega,en]; omega
  rw [y,x,lifted 5 20 2 1 _ (by decide) (by decide),
    lifted 5 1 2 3 _ (by decide) (by decide)]; ring

private theorem low_spec (t : ℕ) :
    3*v t+1=2^(48*t+14) ∧ v t%2=1 ∧ v t%3=1 := by
  let a := 48*t+14
  have md : 2^a ≡ 4 [MOD 9] := by
    dsimp [a]; rw [pow_add,pow_mul]
    have r := ((by decide : 2^48 ≡ 1 [MOD 9]).pow t).mul_right (2^14)
    exact (by simpa only [one_pow,one_mul] using r :
      (2^48)^t*2^14 ≡ 2^14 [MOD 9]).trans (by decide)
  change 2^a%9=4%9 at md
  have double : 2^a=2*2^(48*t+13) := by dsimp [a]; rw [pow_succ]; ring
  have even : 2^a%2=0 := by omega
  change let v := (2^a-1)/3; 3*v+1=2^a ∧ v%2=1 ∧ v%3=1
  dsimp only; omega

theorem witness_rank (t : ℕ) :
    u t%3=2 ∧ landing (L t) (u t)=1 ∧ L t<2*K t-1 ∧
    (2*K t-1)-L t=16*t+4 := by
  obtain ⟨a,b,d⟩ := low_spec t
  have first : landing 5 (u t)=v t := halves 5 (v t)
  have odd : shortcut (v t)=2^(48*t+13) := by
    unfold shortcut; rw [if_neg (by omega),a,pow_succ]; omega
  have goal : landing (48*t+14) (v t)=1 := by
    rw [show 48*t+14=(48*t+13)+1 by omega,landing,odd]
    simpa using halves (48*t+13) 1
  refine ⟨by unfold u; omega,?_,by unfold K L; omega,by unfold K L; omega⟩
  rw [show L t=5+(48*t+14) by unfold L; omega,compose,first]; exact goal

private theorem partial_halves {a b : ℕ} (n : ℕ) (le : a≤b) :
    landing a (2^b*n)=2^(b-a)*n := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,pow_add,Nat.mul_assoc,halves,show a+r-a=r by omega]

theorem no_earlier_lower_hit (t r : ℕ) (short : r<L t) : landing r (u t)≠1 := by
  obtain ⟨eq,odd,_⟩ := low_spec t
  have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 14≤48*t+14 by omega)
  have pos : 1<v t := by omega
  by_cases early : r≤5
  · change landing r (2^5*v t)≠1
    rw [partial_halves _ early]
    have lower := Nat.mul_le_mul_right (v t) (Nat.one_le_two_pow (n:=5-r))
    simp only [Nat.one_mul] at lower; omega
  · let a := r-6
    have split : r=6+a := by dsimp [a]; omega
    have remaining : a<48*t+13 := by dsimp [L] at short; dsimp [a]; omega
    have five : landing 5 (u t)=v t := halves 5 _
    have six : landing 6 (u t)=2^(48*t+13) := by
      rw [show 6=5+1 by decide,compose,five]
      change shortcut (v t)=_
      unfold shortcut; rw [if_neg (by omega),eq,pow_succ]; omega
    have tail : landing a (2^(48*t+13))=2^(48*t+13-a) := by
      simpa using partial_halves 1 remaining.le
    rw [split,compose,six,tail]
    have gt : (2:ℕ)^0<2^(48*t+13-a) :=
      Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega)
    omega

private theorem ten (n : ℕ) (pos : 0<n) :
    landing 10 (2^10*n-94)=81*n-7 := by
  have rep : 2^10*n-94=930+2^10*(n-1) := by omega
  rw [rep,lifted 10 930 74 4 _ (by decide) (by decide)]; omega

private theorem three (n : ℕ) (pos : 0<n) : landing 3 (8*n-7)=9*n-7 := by
  have rep : 8*n-7=1+2^3*(n-1) := by omega
  rw [rep,lifted 3 1 2 2 _ (by decide) (by decide)]; omega

private theorem laps (r n : ℕ) (pos : 0<n) :
    landing (3*r) (8^r*n-7)=9^r*n-7 := by
  induction r generalizing n with
  | zero => simp [landing]
  | succ r ih =>
    rw [show 3*(r+1)=3+3*r by omega,compose,pow_succ 8,
      show 8^r*8*n=8*(8^r*n) by ring,three _ (by positivity),
      show 9*(8^r*n)=8^r*(9*n) by ring,ih _ (by positivity),pow_succ]; ring_nf

theorem upper_landing (t : ℕ) : landing (L t) (P (u t))=3^(K t-1)-7 := by
  let r := 16*t+3
  have elapsed : L t=10+3*r := by dsimp [r,L]; omega
  have rep : P (u t)=3*2^(L t)-94 := by
    obtain ⟨a,_,_⟩ := low_spec t
    rw [show L t=(48*t+14)+5 by unfold L; omega,pow_add]
    unfold P u; omega
  have dyadic : 2^(L t)=2^10*8^r := by rw [elapsed,pow_add,pow_mul]; rfl
  have powers : 9^r*243=3^(K t-1) := by
    rw [show K t-1=2*r+5 by dsimp [K,r]; omega,pow_add 3 (2*r) 5,pow_mul 3 2 r,
      show (3:ℕ)^2=9 by decide,show (3:ℕ)^5=243 by decide]
  rw [rep,dyadic,show 3*(2^10*8^r)=2^10*(8^r*3) by ring,
    elapsed,compose,ten _ (by positivity),show 81*(8^r*3)=8^r*243 by ring,
      laps _ _ (by decide),powers]

theorem alternate_meeting (t : ℕ) : landing (L t+5) (P (u t))=landing 5 (alt t) ∧
    landing (L t+7) (P (u t))=c t := by
  have h : landing (L t+5) (P (u t))=landing 5 (alt t) := by
    rw [compose,upper_landing,five_steps]
  refine ⟨h,?_⟩
  rw [show L t+7=(L t+5)+2 by omega,compose,h,←compose]
  exact (seven_steps t).2.1

private theorem two_cycle (j : ℕ) : landing (2*j+1) 2=1 ∧ oddCount (2*j+1) 2=j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : 2*(j+1)+1=((2*j+1)+1)+1 := by omega
    rw [e]
    change landing (2*j+1) 2=1 ∧ 0+(1+oddCount (2*j+1) 2)=j+1
    exact ⟨ih.1,by rw [ih.2]; omega⟩

theorem original_meeting (t : ℕ) :
    landing (2*K t+6) (P (z t))=c t := by
  let k := K t
  let j := k-1
  have pred : k=j+1 := by dsimp [j,k,K]
  let m := 2*j+1
  have time : 2*K t+6=m+7 := by dsimp [m,j,k,K]; omega
  have rep : P (z t)=2+2^m*9 := by
    unfold P z; rw [show 2*K t-1=m by dsimp [m,j,k,K]; omega]; ring
  obtain ⟨a,b⟩ := two_cycle j
  have odd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=k))
  have share : shortcut (1+3^j*9)=shortcut (3^k) := by
    have eq : 1+3^j*9=3*3^k+1 := by rw [pred,pow_succ]; ring
    rw [eq,shortcut,if_pos (by omega),shortcut,if_neg (by omega)]
  rw [time,compose,rep,landing_cylinder,a,b]
  change landing 6 (shortcut (1+3^j*9))=c t
  rw [share]; exact (seven_steps t).1

theorem shorter_witness (t : ℕ) :
    ∃ w length, w%3=2 ∧ landing length w=1 ∧ length<2*K t-1 ∧
      landing (length+5) (P w)=landing 5 (alt t) ∧
      landing (length+7) (P w)=landing (2*K t+6) (P (z t)) := by
  obtain ⟨a,b,d,_⟩ := witness_rank t
  obtain ⟨x,y⟩ := alternate_meeting t
  exact ⟨u t,L t,a,b,d,x,y.trans (original_meeting t).symm⟩

theorem minimality_step (t : ℕ)
    (prior : ∀ w r, w%3=2 → landing r w=1 → r<2*K t-1 → Good (P w)) :
    Good (alt t) ∧ Good (3^(K t)) ∧ Good (P (z t)) := by
  obtain ⟨a,b,d,_⟩ := witness_rank t
  have partner := prior _ _ a b d
  obtain ⟨x,y⟩ := alternate_meeting t
  have ga := (landing_good (L t+5) (P (u t))).mp partner
  have gc := (landing_good (L t+7) (P (u t))).mp partner
  rw [x] at ga
  rw [y] at gc
  exact ⟨(landing_good 5 _).mpr ga,
    (landing_good 7 _).mpr ((seven_steps t).1.symm ▸ gc),
    (landing_good (2*K t+6) _).mpr ((original_meeting t).symm ▸ gc)⟩

set_option exponentiation.threshold 16384 in
set_option maxRecDepth 8192 in
theorem power_only_subclass (i : ℕ) :
    let t := 165+256*i
    landing 15 (alt t)=landing 15 (3^(K t-3)) ∧
    landing 15 (3^(K t))=landing 15 (3^(K t-3)) := by
  let t := 165+256*i
  let j := K t-3
  have je : j=5289+8192*i := by dsimp [j,K,t]; omega
  have md : 3^j ≡ 5731 [MOD 32768] := by
    rw [je,pow_add,pow_mul]
    simpa using (by decide : 3^5289 ≡ 5731 [MOD 32768]).mul
      ((by decide : 3^8192 ≡ 1 [MOD 32768]).pow i)
  change 3^j%32768=5731%32768 at md
  let n := 3^j/32768
  have rep : 3^j=5731+2^15*n := by
    have e := Nat.mod_add_div (3^j) 32768
    dsimp [n]; omega
  have small : alt t=5729+2^15*n := by change 3^j-2=_; rw [rep]; omega
  have eq : landing 15 (alt t)=landing 15 (3^j) := by
    rw [rep,small,lifted 15 5729 128 6 _ (by decide) (by decide),
        lifted 15 5731 128 6 _ (by decide) (by decide)]
  refine ⟨eq,?_⟩
  have meet := (seven_steps t).1.trans (seven_steps t).2.1.symm
  have same : landing (7+8) (3^(K t))=landing (7+8) (alt t) := by
    rw [compose,compose 7 8 (alt t),meet]
  exact same.trans eq

end CollatzTwelveWitness
