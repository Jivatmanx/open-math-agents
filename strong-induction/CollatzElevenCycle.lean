import CollatzForcedTransfer

/-! The full witness-length induction step for powers with exponent 7 modulo
2^48. Negative auxiliary paths are represented by their positive magnitudes. -/
namespace CollatzElevenCycle
open CollatzStrongInduction CollatzForcedTransfer

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000

private theorem compose (a b n : ℕ) : landing (a+b) n=landing b (landing a n) := by
  induction a generalizing n with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut n)

private theorem halves (t n : ℕ) : landing t (2^t*n)=n := by
  induction t with
  | zero => simp [landing]
  | succ t ih =>
    rw [pow_succ,show 2^t*2*n=2*(2^t*n) by ring,landing]
    simpa [shortcut] using ih

private theorem partial_halves {a b : ℕ} (n : ℕ) (le : a≤b) :
    landing a (2^b*n)=2^(b-a)*n := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,pow_add,Nat.mul_assoc,halves,show a+r-a=r by omega]

private theorem period (n p M : ℕ) (one : 2^p ≡ 1 [MOD M]) :
    2^n ≡ 2^(n%p) [MOD M] := by
  have e := Nat.ModEq.mul_left (2^(n%p)) (one.pow (n/p))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at e
  exact e

def U (h a : ℕ) := 2^h*((2^a-1)/3)

/-- First-hit rank of an eligible one-odd lower path. -/
theorem lower (h a : ℕ) (ha : 4≤a)
    (moduli : (h%2=0 ∧ a%6=4) ∨ (h%2=1 ∧ a%6=2)) :
    U h a%3=2 ∧ 3*U h a+2^h=2^(h+a) ∧ landing (h+a) (U h a)=1 ∧
      ∀ t<h+a, landing t (U h a)≠1 := by
  let v := (2^a-1)/3
  have aLower : (2:ℕ)^4≤2^a := Nat.pow_le_pow_right (by decide) ha
  have ph := period h 2 3 (by decide)
  have pa := period a 6 9 (by decide)
  change 2^h%3=2^(h%2)%3 at ph
  change 2^a%9=2^(a%6)%9 at pa
  have pv : 3*v+1=2^a ∧ (2^h*v)%3=2 := by
    dsimp only [v]
    rw [Nat.mul_mod]
    rcases moduli with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e] at ph <;> rw [f] at pa <;>
      norm_num at ph pa <;> rw [ph] <;> omega
  let b := a-1
  have ab : a=b+1 := by dsimp [b]; omega
  have dy : 2^a=2*2^b := by rw [ab,pow_succ]; ring
  have ev : v%2=1 := by omega
  have gt : 1<v := by omega
  have st : shortcut v=2^b := by rw [shortcut,if_neg (by omega),pv.1,dy]; omega
  have atH : landing h (U h a)=v := halves h v
  have atNext : landing (h+1) (U h a)=2^b := by rw [compose,atH]; exact st
  refine ⟨pv.2,?_,?_,?_⟩
  · change 3*(2^h*v)+2^h=2^(h+a)
    rw [pow_add,←pv.1]; ring
  · rw [show h+a=(h+1)+b by omega,compose,atNext]
    simpa using halves b 1
  · intro t ht
    by_cases first : t≤h
    · change landing t (2^h*v)≠1
      rw [partial_halves _ first]
      have le := Nat.mul_le_mul_right v (Nat.one_le_two_pow (n:=h-t))
      simp only [Nat.one_mul] at le; omega
    · let f := t-(h+1)
      have split : t=(h+1)+f := by dsimp [f]; omega
      have rem : f<b := by omega
      have tail : landing f (2^b)=2^(b-f) := by simpa using partial_halves 1 rem.le
      rw [split,compose,atNext,tail]
      have := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show 0<b-f by omega)
      omega

def trip : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, q => (c,q)
  | t+1, c, q => if c%2=0 then trip t (c/2) q else trip t ((3*c-1)/2) (q+1)

private theorem trip_spec (t c q : ℕ) :
    trip t c q=(magnitudeEnd t c,q+magnitudeCount t c) := by
  induction t generalizing c q with
  | zero => simp [trip,magnitudeEnd,magnitudeCount]
  | succ t ih =>
    by_cases e : c%2=0
    · simp [trip,magnitudeEnd,magnitudeCount,magnitudeStep,e,ih]
    · have f : c%2=1 := by omega
      simp [trip,magnitudeEnd,magnitudeCount,magnitudeStep,f,ih,Nat.add_assoc]

private theorem trip_add (i j c q : ℕ) :
    trip (i+j) c q=trip j (trip i c q).1 (trip i c q).2 := by
  induction i generalizing c q with
  | zero => simp [trip]
  | succ i ih => rw [Nat.succ_add]; by_cases e : c%2=0 <;> simp [trip,e,ih]

private theorem add_laps (i c b q r : ℕ) (entry : trip i c 0=(b,q))
    (lap : trip 11 b 0=(b,7)) : trip (i+11*r) c 0=(b,q+7*r) := by
  induction r with
  | zero => simpa using entry
  | succ r ih =>
    rw [show i+11*(r+1)=i+11*r+11 by omega,trip_add,ih]
    rw [trip_spec] at lap ⊢
    simp only [Nat.zero_add,Prod.mk.injEq] at lap
    simp [lap.1,lap.2]; omega

private theorem tens (r : ℕ) : trip (6*r+12) 10 0=(10,4*r+8) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 6*(r+1)+12=(6*r+12)+6 by omega,trip_add,ih,trip_spec]
    have e : magnitudeEnd 6 10=10 := by decide
    have q : magnitudeCount 6 10=4 := by decide
    simp [e,q]; omega

/-- k=4r+7 and L=6r+12. The alternate has an explicit first hit,
and its upper endpoint is 9*3^k-10. -/
theorem preliminary (r : ℕ) :
    ∃ u : ℕ, u%3=2 ∧ 3*u+4=2^(6*r+12) ∧ landing (6*r+12) u=1 ∧
      (∀ t<6*r+12, landing t u≠1) ∧
      2*(4*r+7)-1-(6*r+12)=2*r+1 ∧
      landing (6*r+12) (9*u+2)=9*3^(4*r+7)-10 := by
  obtain ⟨e,eq,h,f⟩ := lower 2 (6*r+10) (by omega) (Or.inl ⟨by decide,by omega⟩)
  rw [show 2+(6*r+10)=6*r+12 by omega] at eq h f
  let u := U 2 (6*r+10)
  change 3*u+4=2^(6*r+12) at eq
  have rep : (9*u+2)+10=2^(6*r+12)*3 := by omega
  have seed := tens r
  rw [trip_spec] at seed
  simp only [Nat.zero_add,Prod.mk.injEq] at seed
  have out := (complementary _ _ _ _ rep).1
  rw [seed.1,seed.2,←pow_succ,show 4*r+8+1=(4*r+7)+2 by omega,pow_add] at out
  exact ⟨u,e,eq,h,f,by omega,by omega⟩

private theorem dyadic (s : ℕ) : ∃ v : ℕ, 3^(2^(s+1))=1+2^(s+3)*v := by
  induction s with
  | zero => exact ⟨1,by decide⟩
  | succ s ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+2^(s+2)*v^2,?_⟩
    rw [pow_succ 2 (s+1),pow_mul 3 (2^(s+1)) 2,h,
      show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3),pow_succ 2 (s+2)]
    ring

private theorem source (s n : ℕ) : ∃ v : ℕ, 3^(2^(s+1)*n)=1+2^(s+3)*v := by
  obtain ⟨x,h⟩ := dyadic s
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+x+2^(s+3)*v*x,?_⟩
    rw [Nat.mul_succ,pow_add,hv,h]; ring

private theorem lifted_meeting (n s B H : ℕ) (hb : B≤3^s) (hh : H≤50)
    (hit : landing H (3^7)=landing H (3^s-B))
    (slope : 7+oddCount H (3^7)=s+oddCount H (3^s-B)) :
    landing H (3^(7+2^48*n))=landing H (3^(s+2^48*n)-B) := by
  obtain ⟨v,h⟩ := source 47 n
  change 3^(2^48*n)=1+2^50*v at h
  let j := 2^(50-H)*v
  have sourceH : 3^(2^48*n)=1+2^H*j := by
    dsimp only [j]; rw [←Nat.mul_assoc,←pow_add,show H+(50-H)=50 by omega,h]
  have hi : 3^(7+2^48*n)=3^7+2^H*(3^7*j) := by rw [pow_add,sourceH]; ring
  have lo : 3^(s+2^48*n)-B=(3^s-B)+2^H*(3^s*j) := by
    rw [pow_add,sourceH,show 3^s*(1+2^H*j)=3^s+2^H*(3^s*j) by ring]; omega
  rw [hi,lo,landing_cylinder,landing_cylinder,hit]
  have scales := congrArg (fun a : ℕ => (3:ℕ)^a) slope
  simp only [pow_add] at scales
  nlinarith only [congrArg (fun z : ℕ => z*j) scales]

structure Row where
  h : ℕ
  B : ℕ
  s : ℕ
  H : ℕ
  i : ℕ
  q : ℕ
  laps : ℕ
  deriving DecidableEq

def N0 (w : Row) := w.i+11*w.laps

/-- The finite facts sufficient to extend one row by k += 42 and N += 66. -/
def Checks (r : ℕ) (w : Row) : Prop :=
  trip w.i (3*2^w.h-2) 0=(w.B,w.q) ∧ trip 11 w.B 0=(w.B,7) ∧
  w.B≤3^w.s ∧ w.H≤50 ∧
  landing w.H (3^7)=landing w.H (3^w.s-w.B) ∧
  7+oddCount w.H (3^7)=w.s+oddCount w.H (3^w.s-w.B) ∧
  7+(w.q+7*w.laps+1)=8400+r+w.s ∧ w.h+4≤N0 w ∧ N0 w<2*(8400+r)-1 ∧
  ((w.h%2=0 ∧ (N0 w-w.h)%6=4) ∨ (w.h%2=1 ∧ (N0 w-w.h)%6=2))

instance (r : ℕ) (w : Row) : Decidable (Checks r w) := by unfold Checks; infer_instance

def Shorter (k : ℕ) : Prop := ∃ u N a H : ℕ, u%3=2 ∧ landing N u=1 ∧
  (∀ t<N, landing t u≠1) ∧ N<2*k-1 ∧ landing a (9*u+2)=landing H (3^k)

private theorem row_proof (n r v : ℕ) (w : Row)
    (kEq : 7+2^48*n=8400+r+42*v) (ok : Checks r w) : Shorter (7+2^48*n) := by
  obtain ⟨start,lap,hb,hh,hit,slope,balance,nb,saving,moduli⟩ := ok
  let t := w.laps+6*v
  let N := w.i+11*t
  let a := N-w.h
  have nEq : N=N0 w+66*v := by dsimp only [t,N,N0]; omega
  have len : w.h+a=N := by dsimp only [a]; omega
  have ha : 4≤a := by dsimp only [a]; omega
  have modes : (w.h%2=0 ∧ a%6=4) ∨ (w.h%2=1 ∧ a%6=2) := by
    dsimp only [a]; omega
  obtain ⟨eligible,identity,lowerHit,first⟩ := lower w.h a ha modes
  rw [len] at identity lowerHit first
  let u := U w.h a
  have rep : 9*u+2+(3*2^w.h-2)=2^N*3 := by
    have powPos := Nat.one_le_two_pow (n:=w.h)
    change 3*u+2^w.h=2^N at identity; omega
  have seed := add_laps _ _ _ _ t start lap
  rw [trip_spec] at seed
  simp only [Nat.zero_add,Prod.mk.injEq] at seed
  obtain ⟨out,_⟩ := complementary N (9*u+2) (3*2^w.h-2) 3 rep
  change magnitudeEnd N (3*2^w.h-2)=w.B ∧ magnitudeCount N (3*2^w.h-2)=w.q+7*t at seed
  rw [seed.1,seed.2,←pow_succ] at out
  have exp : w.q+7*t+1=w.s+2^48*n := by dsimp only [t]; omega
  rw [exp] at out
  have high := lifted_meeting n w.s w.B w.H hb hh hit slope
  refine ⟨u,N,N+w.H,w.H,eligible,lowerHit,first,by omega,?_⟩
  rw [compose,show landing N (9*u+2)=3^(w.s+2^48*n)-w.B by omega]
  exact high.symm

/-- h, magnitude of the cycle phase, base exponent, meeting time, entry time,
entry odd count, and laps for the representative exponent 8400+r. -/
def row : ℕ → Row
  | 1 => ⟨4,34,8,41,2,1,1200⟩
  | 3 => ⟨3279,136,10,41,15896,7964,63⟩
  | 5 => ⟨11,61,7,41,24,11,1199⟩
  | 7 => ⟨64,34,8,41,360,189,1174⟩
  | 9 => ⟨42,61,7,41,261,141,1181⟩
  | 11 => ⟨26,136,10,41,163,90,1189⟩
  | 13 => ⟨491,61,7,41,2547,1300,1016⟩
  | 15 => ⟨26,136,6,50,163,90,1189⟩
  | 17 => ⟨18,34,7,41,62,30,1198⟩
  | 19 => ⟨1406,61,7,41,6811,3413,715⟩
  | 21 => ⟨65,34,8,41,361,189,1176⟩
  | 23 => ⟨14,136,10,41,48,25,1200⟩
  | 25 => ⟨29,136,10,41,166,90,1191⟩
  | 27 => ⟨14,136,6,50,48,25,1200⟩
  | 29 => ⟨18,61,7,41,69,35,1199⟩
  | 31 => ⟨4,136,6,50,11,8,1203⟩
  | 33 => ⟨64,136,10,41,369,196,1177⟩
  | 35 => ⟨11,34,7,41,17,6,1204⟩
  | 37 => ⟨64,136,6,50,369,196,1177⟩
  | 39 => ⟨14,34,8,41,39,18,1203⟩
  | 41 => ⟨29,34,8,41,157,83,1194⟩
  | _ => ⟨0,0,0,0,0,0,0⟩

private theorem checked (i : Fin 21) : Checks (2*i.val+1) (row (2*i.val+1)) := by
  fin_cases i <;> decide +kernel

private theorem small : Shorter 7 := by
  obtain ⟨e,_,l,f⟩ := lower 4 4 (by decide) (by decide)
  change (80:ℕ)%3=2 at e
  change landing 8 80=1 at l
  change ∀ t<8, landing t 80≠1 at f
  exact ⟨80,8,22,41,e,l,f,by decide,by decide⟩

theorem shorter_witness (n : ℕ) : Shorter (7+2^48*n) := by
  by_cases zero : n=0
  · simpa [zero] using small
  let k := 7+2^48*n
  let r := k%42
  let ix : Fin 21 := ⟨r/2,by dsimp [r]; omega⟩
  have odd : k%2=1 := by dsimp [k]; omega
  have rem : 2*ix.val+1=r := by dsimp [ix,r]; omega
  have bound : 8400≤k := by dsimp [k]; omega
  have eq : 7+2^48*n=8400+r+42*(k/42-200) := by change k=8400+r+42*(k/42-200); dsimp [r]; omega
  have ok := checked ix
  rw [rem] at ok
  exact row_proof _ _ _ _ eq ok

theorem minimality_step (n : ℕ)
    (prior : ∀ u a : ℕ, u%3=2 → landing a u=1 → a<2*(7+2^48*n)-1 → Good (9*u+2)) :
    Good (3^(7+2^48*n)) ∧ Good (9*2^(2*(7+2^48*n)-1)+2) := by
  let k := 7+2^48*n
  obtain ⟨u,N,a,H,e,low,_,short,hit⟩ := shorter_witness n
  have g := (landing_good a _).mp (prior u N e low short)
  rw [hit] at g
  have high : Good (3^k) := (landing_good H _).mpr g
  refine ⟨high,?_⟩
  let v := k-1
  have ek : k=v+1 := by dsimp [k,v]; omega
  have ez : 2^(2*k-1)=2*4^v*1 := by
    rw [show 2*k-1=2*v+1 by omega,pow_succ,pow_mul]; ring
  change Good (9*2^(2*k-1)+2)
  rw [ez]
  apply (even_index_odd_exponent v 1 (by decide)).mpr
  simpa [←ek] using high

/-- The observed 76-step switch also gives an infinite class of its own. -/
theorem meeting_88519 (n : ℕ) :
    landing 76 (3^(88519+2^74*n))=landing 76 (9*3^(88519+2^74*n)-10) := by
  let x : ℕ := 3^88519
  have data : landing 76 x=landing 76 (9*x-10) ∧
      oddCount 76 x=41 ∧ oddCount 76 (9*x-10)=39 := by decide +kernel
  obtain ⟨v,src⟩ := source 73 n
  change 3^(2^74*n)=1+2^76*v at src
  have hi : 3^(88519+2^74*n)=x+2^76*(x*v) := by
    rw [pow_add,src]; change x*(1+2^76*v)=_; ring
  have pos : 2≤x := Nat.le_trans (by decide : 2≤3^1)
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by decide : 1≤88519))
  have lo : 9*3^(88519+2^74*n)-10=(9*x-10)+2^76*(9*(x*v)) := by rw [hi]; omega
  rw [lo,hi,landing_cylinder,landing_cylinder,data.1,data.2.1,data.2.2]
  ring

end CollatzElevenCycle
