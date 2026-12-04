import CollatzForcedTransfer

/-! Exact lower ranks for a variable cofactor and a full interval of upper
endpoints. All lengths are numbers of shortcut departures. -/
namespace CollatzMinusOneWindow
open CollatzStrongInduction CollatzForcedTransfer CollatzLatePowers

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem times (a b n : ℕ) : landing (a+b) n=landing b (landing a n) := by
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

private theorem first_after {x v N j : ℕ} (endp : landing N x=v)
    (before : ∀ i<N, landing i x≠1) (tail : FirstHit v j) : FirstHit x (N+j) := by
  refine ⟨by rw [times,endp]; exact tail.1,?_⟩
  intro i hi
  by_cases e : i<N
  · exact before i e
  · have rep : i=N+(i-N) := by omega
    nth_rw 1 [rep]; rw [times,endp]; exact tail.2 _ (by omega)

theorem halving_rank (b v j : ℕ) (pos : 0<v) (tail : FirstHit v j) :
    FirstHit (2^b*v) (b+j) := by
  apply first_after (halves b v) _ tail
  intro i lt
  rw [partial_halves _ lt.le]
  have h := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show 0<b-i by omega)
  have le := Nat.mul_le_mul_left (2^(b-i)) (show 1≤v by omega)
  simp only [Nat.mul_one] at le; omega

private theorem period (n p M : ℕ) (one : 2^p ≡ 1 [MOD M]) :
    2^n ≡ 2^(n%p) [MOD M] := by
  have e := Nat.ModEq.mul_left (2^(n%p)) (one.pow (n/p))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at e
  exact e

def lower (h a v : ℕ) := 2^h*((2^a*v-1)/3)

private theorem lower_spec (h a v j ell : ℕ) (hv : 0<v) (fv : FirstHit v j)
    (ha : 4≤a) (vl : v ≡ 2^ell [MOD 9])
    (selector : (a+ell)%6=if h%2=0 then 4 else 2) :
    let u := lower h a v
    u%3=2 ∧ 3*u+2^h=2^(h+a)*v ∧ FirstHit u (h+a+j) := by
  let w := (2^a*v-1)/3
  have ph := period h 2 3 (by decide)
  have pa := (Nat.ModEq.mul_left (2^a) vl).trans
    (show 2^a*2^ell ≡ 2^((a+ell)%6) [MOD 9] by
      rw [←pow_add]; exact period _ 6 9 (by decide))
  change 2^h%3=2^(h%2)%3 at ph
  change (2^a*v)%9=2^((a+ell)%6)%9 at pa
  have size : 16≤2^a*v := calc
    16 = (2:ℕ)^4 := by decide
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    _ ≤ 2^a*v := by simpa using Nat.mul_le_mul_left (2^a) (show 1≤v by omega)
  have arithmetic : 3*w+1=2^a*v ∧ (2^h*w)%3=2 := by
    dsimp only [w]; rw [Nat.mul_mod]; rw [selector] at pa
    by_cases e : h%2=0
    · rw [e] at ph; simp [e] at pa; norm_num at ph pa; rw [ph]; omega
    · have f : h%2=1 := by omega
      rw [f] at ph; simp [e] at pa; norm_num at ph pa; rw [ph]; omega
  let b := a-1
  have ab : a=b+1 := by dsimp [b]; omega
  have dy : 2^a*v=2*(2^b*v) := by rw [ab,pow_succ]; ring
  have odd : w%2=1 := by omega
  have big : 1<w := by omega
  have st : shortcut w=2^b*v := by rw [shortcut,if_neg (by omega),arithmetic.1,dy]; omega
  have fw : FirstHit w (a+j) := by
    have rest := halving_rank b v j hv fv
    rw [show a+j=1+(b+j) by omega]
    apply first_after (v:=2^b*v) (by exact st) _ rest
    intro i hi; have : i=0 := by omega
    rw [this]; change w≠1; omega
  dsimp only
  refine ⟨arithmetic.2,?_,?_⟩
  · change 3*(2^h*w)+2^h=2^(h+a)*v
    calc
      _ = 2^h*(3*w+1) := by ring
      _ = _ := by rw [arithmetic.1,pow_add]; ring
  · rw [Nat.add_assoc]; exact halving_rank h w (a+j) (by omega) fw

structure Seed where
  h : ℕ
  A : ℕ
  Q : ℕ

private def seed : ℕ → Seed
  | 0 => ⟨6,17,6⟩
  | 1 => ⟨3,6,1⟩
  | 2 => ⟨1,2,0⟩
  | 3 => ⟨115,470,223⟩
  | 4 => ⟨77,348,170⟩
  | _ => ⟨0,0,0⟩

private def OK (r : ℕ) (s : Seed) : Prop :=
  s.h≤115 ∧ s.Q≤s.A ∧ s.Q≤223 ∧ s.A-s.Q≤247 ∧
  (s.A-s.Q=247 → r%2=1) ∧
  (r+(s.A-s.Q))%6=(s.h+(if s.h%2=0 then 4 else 2)+1)%6 ∧
  magnitudeEnd s.A (3*2^s.h-2)=1 ∧ magnitudeCount s.A (3*2^s.h-2)=s.Q ∧
  (s.A=0 ∨ magnitudeEnd (s.A-1) (3*2^s.h-2)≠1)

private instance (r : ℕ) (s : Seed) : Decidable (OK r s) := by unfold OK; infer_instance
private theorem table (r : Fin 6) : OK r.val (seed r.val) := by fin_cases r <;> decide +kernel

private theorem fixed_one (t : ℕ) : magnitudeEnd t 1=1 ∧ magnitudeCount t 1=t := by
  induction t with
  | zero => decide
  | succ t ih =>
    change magnitudeEnd t 1=1 ∧ 1+magnitudeCount t 1=t+1
    exact ⟨ih.1,by rw [ih.2]; omega⟩

private theorem mag_times (a b c : ℕ) :
    magnitudeEnd (a+b) c=magnitudeEnd b (magnitudeEnd a c) ∧
    magnitudeCount (a+b) c=magnitudeCount a c+magnitudeCount b (magnitudeEnd a c) := by
  induction a generalizing c with
  | zero => simp [magnitudeEnd,magnitudeCount]
  | succ a ih =>
    obtain ⟨e,q⟩ := ih (magnitudeStep c)
    rw [Nat.succ_add]; simp [magnitudeEnd,magnitudeCount,e,q,Nat.add_assoc]

/-- The original exponent may be fixed before m or the lower cofactor is used. -/
theorem witness_window (k m v j : ℕ) (hk : 248≤k) (lo : 224≤m) (hi : m+248≤2*k)
    (hv : v%3=1) (fv : FirstHit v j) :
    ∃ u N h, u%3=2 ∧ 3*u+2^h=2^N*v ∧ FirstHit u (N+j) ∧
      N+j+2≤2*k-1+j ∧ landing N (9*u+2)=3^m*v-1 := by
  have vp : 0<v := by omega
  obtain ⟨ell,vl,ellEven⟩ : ∃ ell : ℕ, v ≡ 2^ell [MOD 9] ∧ ell%2=0 := by
    rcases (show v%9=1 ∨ v%9=4 ∨ v%9=7 by omega) with a|a|a
    · exact ⟨0,a,by decide⟩
    · exact ⟨2,a,by decide⟩
    · exact ⟨4,a,by decide⟩
  let r : Fin 6 := ⟨(m+ell)%6,by omega⟩
  let s := seed r.val
  obtain ⟨hb,qa,qb,eb,expensive,res,endp,count,_⟩ := table r
  change (r.val+(s.A-s.Q))%6=(s.h+(if s.h%2=0 then 4 else 2)+1)%6 at res
  change s.h≤115 at hb; change s.Q≤s.A at qa; change s.Q≤223 at qb
  change s.A-s.Q≤247 at eb
  let N := m+(s.A-s.Q)-1
  let a := N-s.h
  let u := lower s.h a v
  have nEq : s.h+a=N := by dsimp [a,N]; omega
  have mode : (a+ell)%6=if s.h%2=0 then 4 else 2 := by
    dsimp only [r] at res
    dsimp only [a,N]; split <;> rename_i e <;> simp [e] at res <;> omega
  obtain ⟨elig,id,rank⟩ := lower_spec s.h a v j ell vp fv (by dsimp [a,N]; omega) vl mode
  rw [nEq] at id rank
  have rep : 9*u+2+(3*2^s.h-2)=2^N*(3*v) := by
    change 3*u+2^s.h=2^N*v at id
    rw [show 2^N*(3*v)=3*(2^N*v) by ring,←id]
    have := Nat.one_le_two_pow (n:=s.h); omega
  have clock : s.A+(N-s.A)=N := by dsimp [N]; omega
  obtain ⟨dest,odds⟩ := mag_times s.A (N-s.A) (3*2^s.h-2)
  change magnitudeEnd s.A (3*2^s.h-2)=1 at endp
  change magnitudeCount s.A (3*2^s.h-2)=s.Q at count
  rw [clock,endp,(fixed_one _).1] at dest
  rw [clock,endp,count,(fixed_one _).2] at odds
  have out := (complementary N (9*u+2) (3*2^s.h-2) (3*v) rep).1
  rw [dest,odds,←Nat.mul_assoc,←pow_succ,show s.Q+(N-s.A)+1=m by dsimp [N]; omega] at out
  have saving : N+j+2≤2*k-1+j := by
    dsimp only [N]
    by_cases e : s.A-s.Q=247
    · have odd := expensive e; change ((m+ell)%6)%2=1 at odd; omega
    · omega
  exact ⟨u,N,s.h,elig,id,rank,saving,by omega⟩

def Prior (t : ℕ) := ∀ u j, u%3=2 → FirstHit u j → j<t → Good (9*u+2)

theorem interval_good (k m v j : ℕ) (hk : 248≤k) (lo : 224≤m) (hi : m+248≤2*k)
    (hv : v%3=1) (fv : FirstHit v j) (prior : Prior (2*k-1+j)) : Good (3^m*v-1) := by
  obtain ⟨u,N,_,elig,_,rank,short,hit⟩ := witness_window k m v j hk lo hi hv fv
  have h := (landing_good N _).mp (prior _ _ elig rank (by omega))
  rwa [hit] at h

theorem four (X : ℕ) (res : X%16=3) :
    landing 4 X=(9*X+5)/16 ∧ landing 4 (X-1)=(9*X+5)/16 := by
  let b := X/16
  have x : X=3+2^4*b := by dsimp [b]; omega
  have y : X-1=2+2^4*b := by omega
  have hi := landing_cylinder 4 3 b
  have lo := landing_cylinder 4 2 b
  change landing 4 (3+2^4*b)=2+3^2*b at hi
  change landing 4 (2+2^4*b)=2+3^2*b at lo
  constructor
  · rw [x,hi]; omega
  · rw [y,lo]; omega

theorem cofactor_step (k v j : ℕ) (hk : 248≤k) (hv : v%3=1) (fv : FirstHit v j)
    (res : (3^k*v)%16=3) (prior : Prior (2*k-1+j)) : Good (3^k*v) := by
  have g := interval_good k k v j hk (by omega) (by omega) hv fv prior
  obtain ⟨x,y⟩ := four _ res
  exact (landing_good 4 _).mpr ((x.trans y.symm) ▸ (landing_good 4 _).mp g)

private def smallTime (i : ℕ) := ([
  5,62,32,89,127,173,257,257,303,303,303,333,
  333,490,490,490,485,528,528,528,837,837,837,837,
  837,837,818,837,940,818,818,940,940,902,902,1116,
  1143,1143,1143,1143,1143,1143,1143,1143,1143,1154,1143,1154,
  1704,1552,1704,1704,1704,1704,1704,1720,1704,1704,1704,1704,
  1704,1704] : List ℕ).getD i 0

private theorem small_checked (i : Fin 62) :
    landing (smallTime i.val) (3^(4*i.val+1))=1 := by fin_cases i <;> decide +kernel

theorem all_one_mod_four (k : ℕ) (cls : k%4=1) (prior : Prior (2*k-1)) : Good (3^k) := by
  by_cases large : 248≤k
  · have rep : k=4*(k/4)+1 := by omega
    have res : (3^k*1)%16=3 := by
      have e := (((by decide : 3^4 ≡ 1 [MOD 16]).pow (k/4)).mul_right 3)
      have f : 3^k ≡ 3 [MOD 16] := by
        nth_rw 1 [rep]; rw [pow_add,pow_mul]; simpa only [one_pow,one_mul,pow_one] using e
      change 3^k%16=3 at f
      simpa using f
    have base : FirstHit 1 0 := ⟨rfl,by omega⟩
    simpa using cofactor_step k 1 0 large (by decide) base res (by simpa using prior)
  · let i : Fin 62 := ⟨k/4,by omega⟩
    have e := small_checked i
    rw [show 4*i.val+1=k by dsimp [i]; omega] at e
    exact (landing_good (smallTime i.val) _).mpr (e.symm ▸ good_one)

private theorem cycle_two (j : ℕ) : landing (2*j+1) 2=1 ∧ oddCount (2*j+1) 2=j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=((2*j+1)+1)+1 by omega]
    change landing (2*j+1) 2=1 ∧ 0+(1+oddCount (2*j+1) 2)=j+1
    exact ⟨ih.1,by rw [ih.2]; omega⟩

theorem original_upper (k v : ℕ) (hk : 0<k) (odd : v%2=1) :
    landing (2*k) (9*(2^(2*k-1)*v)+2)=shortcut (3^k*v) := by
  let j := k-1
  have eq : k=j+1 := by dsimp [j]; omega
  have time : 2*k=(2*j+1)+1 := by omega
  have rep : 9*(2^(2*k-1)*v)+2=2+2^(2*j+1)*(9*v) := by
    rw [show 2*k-1=2*j+1 by omega]; ring
  obtain ⟨ep,count⟩ := cycle_two j
  have powOdd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=k))
  have xv : (3^k*v)%2=1 := by rw [Nat.mul_mod,powOdd,odd]
  have id : 1+3^j*(9*v)=3*(3^k*v)+1 := by rw [eq,pow_succ]; ring
  rw [rep,time,times,landing_cylinder,ep,count,id]
  change shortcut (3*(3^k*v)+1)=shortcut (3^k*v)
  rw [shortcut,if_pos (by omega),shortcut,if_neg (by omega)]

theorem cofactor_closes (k v j : ℕ) (hk : 248≤k) (hv : v%3=1) (odd : v%2=1)
    (fv : FirstHit v j) (res : (3^k*v)%16=3) (prior : Prior (2*k-1+j)) :
    Good (9*(2^(2*k-1)*v)+2) := by
  apply (landing_good (2*k) _).mpr
  rw [original_upper k v (by omega) odd]
  exact (shortcut_good _).mp (cofactor_step k v j hk hv fv res prior)

theorem example_252 :
    let u := lower 6 256 19
    u%3=2 ∧ FirstHit (2^503*19) 517 ∧ FirstHit u 276 ∧
      landing 262 (9*u+2)=3^252*19-1 ∧ landing 4 (3^252*19)=landing 4 (3^252*19-1) := by
  have fv : FirstHit 19 14 := ⟨by decide,by intro t bound; interval_cases t <;> decide⟩
  have low := lower_spec 6 256 19 14 0 (by decide) fv (by decide) (by decide) (by decide)
  have f := four (3^252*19) (by decide)
  exact ⟨low.1,halving_rank 503 19 14 (by decide) fv,low.2.2,by decide +kernel,f.1.trans f.2.symm⟩

/-- The same finite parity words apply to each live cofactor in the cylinder. -/
theorem lift_pair (t r s w : ℕ) (pos : 0<s*r)
    (meet : landing t r=landing t (s*r-1))
    (grade : 3^(oddCount t r)=s*3^(oddCount t (s*r-1))) :
    landing t (r+2^t*w)=landing t (s*(r+2^t*w)-1) := by
  have rep : s*(r+2^t*w)-1=(s*r-1)+2^t*(s*w) := by
    rw [show s*(r+2^t*w)=s*r+2^t*(s*w) by ring]; omega
  rw [rep,landing_cylinder,landing_cylinder,meet,grade]; ring

theorem ten_alternatives (w : ℕ) :
    landing 10 (651+1024*w)=landing 10 (9*(651+1024*w)-1) ∧
    landing 10 (587+1024*w)=landing 10 ((587+1024*w)-1) := by
  refine ⟨lift_pair 10 651 9 w (by decide) (by decide) (by decide),?_⟩
  simpa using lift_pair 10 587 1 w (by decide) (by decide) (by decide)

private theorem binary_period (s : ℕ) : ∃ v : ℕ, 3^(2^(s+1))=1+2^(s+3)*v := by
  induction s with
  | zero => exact ⟨1,by decide⟩
  | succ s ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+2^(s+2)*v^2,?_⟩
    rw [pow_succ 2 (s+1),pow_mul 3 (2^(s+1)) 2,h,
      show s+1+3=(s+3)+1 by omega,pow_succ 2 (s+3),pow_succ 2 (s+2)]
    ring

private theorem periods (s n : ℕ) : ∃ v : ℕ, 3^(2^(s+1)*n)=1+2^(s+3)*v := by
  obtain ⟨x,h⟩ := binary_period s
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+x+2^(s+3)*v*x,?_⟩
    rw [Nat.mul_succ,pow_add,hv,h]; ring

theorem shifted_twelve (n : ℕ) :
    let k := 3+2^62*n
    landing 64 (3^k)=landing 64 (3^(k+12)-1) := by
  dsimp only
  obtain ⟨v,h⟩ := periods 61 n
  change 3^(2^62*n)=1+2^64*v at h
  have rep : 3^(3+2^62*n)=27+2^64*(27*v) := by rw [pow_add,h]; ring
  rw [pow_add 3 (3+2^62*n) 12,rep,Nat.mul_comm (27+_) (3^12)]
  exact lift_pair 64 27 (3^12) (27*v) (by decide) (by decide) (by decide)

private theorem good_from_hit (a b x y : ℕ) (hit : landing a x=landing b y) (g : Good y) :
    Good x := (landing_good a x).mpr (Eq.mpr (congrArg Good hit) ((landing_good b y).mp g))

theorem shifted_twelve_step (n : ℕ) :
    let k := 3+2^62*n
    Prior (2*k-1) → Good (3^k) := by
  intro k prior
  by_cases zero : n=0
  · have eq : k=3 := by simp [k,zero]
    rw [eq]
    exact good_from_hit 70 0 (3^3) 1 (by decide) good_one
  · have h : 260≤k := by dsimp [k]; omega
    have fv : FirstHit 1 0 := ⟨rfl,by omega⟩
    have g := interval_good k (k+12) 1 0 (by omega) (by omega) (by omega)
      (by decide) fv (by simpa using prior)
    simp only [Nat.mul_one] at g
    exact good_from_hit 64 64 (3^k) (3^(k+12)-1) (shifted_twelve n) g

end CollatzMinusOneWindow
