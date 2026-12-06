import CollatzMixedCore

/-! The odd surplus above a+H tends to infinity along proper visitors under
the original numerical tripling prior. Finite first-hit profiles give a
pointwise integer version for each exponent. -/
namespace CollatzMixedExcess
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzCrest
open CollatzTriplingCertificate CollatzRunVisitors CollatzMixedCore
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1500000

private theorem one_profile (t : ℕ) : landing t 1=1+t%2 ∧ 2*oddCount t 1=t+t%2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨v,p⟩ := clocks t 1 1
    rw [ih.1] at v p
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · rw [h] at v p
      change landing (t+1) 1=2 at v
      change oddCount (t+1) 1=oddCount t 1+1 at p
      omega
    · rw [h] at v p
      change landing (t+1) 1=1 at v
      change oddCount (t+1) 1=oddCount t 1+0 at p
      omega

theorem cycle_cost {J i a P E : ℕ} (C : Core J i a P E) (ip : 1 ≤ i) (tau : ℕ)
    (root : landing tau C.g=1) (few : oddCount tau C.g<J) :
    i=1 ∧ C.l=0 ∧ C.c=1 ∧ C.t+2*oddCount tau C.g=tau+2*J := by
  have le : tau≤C.t := by
    by_contra! no
    have cnt := (clocks C.t (tau-C.t) C.g).2
    rw [show C.t+(tau-C.t)=tau by omega,C.odd] at cnt
    omega
  obtain ⟨v,p⟩ := clocks tau (C.t-tau) C.g
  rw [show tau+(C.t-tau)=C.t by omega,root,C.hit,(one_profile (C.t-tau)).1] at v
  rw [show tau+(C.t-tau)=C.t by omega,root,C.odd] at p
  have cc : C.c≤2 := by omega
  have lo := C.low
  have hi := C.high
  have tw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ip
  have lzero : C.l=0 := by
    by_contra! nz
    have t1 := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) C.l
    have t2 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤C.l by omega)
    have t3 := Nat.mul_le_mul_right (3^C.l) tw
    change 3≤3^C.l at t2
    change 2*3^C.l≤2^i*3^C.l at t3
    omega
  rw [lzero] at hi lo p
  simp only [pow_zero,Nat.mul_one,Nat.add_zero] at hi lo p
  have ie : i=1 := by
    by_contra! no
    have bad := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2 ≤ i by omega)
    norm_num at bad;omega
  have powi : (2:ℕ)^i=2 := by simp [ie]
  have endone : C.c=1 := by rw [powi] at lo hi;omega
  have ord := (one_profile (C.t-tau)).2
  exact ⟨ie,lzero,endone,by omega⟩

def Records (J N O T : ℕ) := ∀ g, 0<g → g≤N → ∃ tau,
  landing tau g=1 ∧ oddCount tau g≤O ∧ T+2*oddCount tau g≤tau+2*J

private theorem grow (v w k K : ℕ) (le : k≤K) (h : v*2^k<w*3^k) : v*2^K<w*3^K := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  have x := Nat.mul_lt_mul_of_pos_right h (by positivity : 0<2^b)
  have y := Nat.mul_le_mul_left (w*3^k) (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) b)
  rw [pow_add,pow_add];nlinarith only [x,y]

theorem odd_exclusion {J i a P E N O T K : ℕ} (C : Core J i a P E) (ip : 1 ≤ i)
    (data : Records J N O T) (big : O<J) (size : 4*3^K≤(N+1)*2^K)
    (clocksTooLong : 4*3^J*3^K≤2^(T+1)*2^K) : K<C.k := by
  by_contra! le
  have sz := grow C.g 4 C.k K le (by simpa only [Nat.mul_comm C.g] using core_size C)
  have gp : C.g≤N := by
    have h := sz.trans_le size
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)
  obtain ⟨tau,root,ods,time⟩ := data C.g C.gp gp
  have cyc := (cycle_cost C ip tau root (by omega)).2.2.2
  have length : T+1≤C.t+i := by omega
  have powle := Nat.mul_le_mul_right (2^K) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) length)
  have cap := grow (2^(C.t+i)) (4*3^J) C.k K le (by nlinarith only [C.scale])
  omega

theorem even_exclusion {J i a P E N O T B : ℕ} (C : Core J i a P E) (ip : 1 ≤ i) (hi : i≤2)
    (data : Records J N O T) (big : O<J) (size : 2^(J+B+2)≤(N+1)*3^J)
    (short : J+B<T) : B<E := by
  by_contra! le
  have cap := C.evens
  have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show C.t+i≤J+B+2 by omega)
  have gwise : C.g≤N := by
    have h : C.g*3^J<(N+1)*3^J := by nlinarith only [C.gbound,bound,size]
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)
  obtain ⟨tau,root,ods,time⟩ := data C.g C.gp gwise
  have cyc := (cycle_cost C ip tau root (by omega)).2.2.2
  omega

private theorem finite_clocks (N : ℕ) : ∃ L, ∀ g≤N, Good g → ∃ tau≤L, landing tau g=1 := by
  classical
  induction N with
  | zero =>
    by_cases h : Good 0
    · obtain ⟨t,root,_⟩ := CollatzBalancedDeadline.good_first h
      exact ⟨t,fun g le _ => ⟨t,by omega,by simpa [show g=0 by omega] using root⟩⟩
    · exact ⟨0,fun g le good => False.elim (h (by simpa [show g=0 by omega] using good))⟩
  | succ n ih =>
    obtain ⟨L,all⟩ := ih
    by_cases h : Good (n+1)
    · obtain ⟨t,root,_⟩ := CollatzBalancedDeadline.good_first h
      refine ⟨max L t,?_⟩;intro g le good
      by_cases eq : g=n+1
      · exact ⟨t,by omega,eq.symm ▸ root⟩
      · obtain ⟨s,ls,hit⟩ := all g (by omega) good;exact ⟨s,by omega,hit⟩
    · refine ⟨L,?_⟩;intro g le good
      have ne : g≠n+1 := fun eq => h (eq ▸ good)
      exact all g (by omega) good

private theorem ratio (j n : ℕ) (le : 3*j≤n) : 2^j*3^n≤4^n := by
  have f := Nat.pow_le_pow_left (by decide : (2:ℕ)*3^3≤4^3) j
  rw [Nat.mul_pow,←pow_mul,←pow_mul] at f
  have comb := Nat.mul_le_mul f (Nat.pow_le_pow_left (by decide : (3:ℕ)≤4) (n-3*j))
  rw [Nat.mul_assoc,←pow_add,←pow_add,show 3*j+(n-3*j)=n by omega] at comb
  exact comb

private theorem time_bound (J L K : ℕ) (large : 3*(2*L+K+1)≤J) :
    4*3^J*3^K≤2^(2*(J-L)+1)*2^K := by
  have growth := ratio (2*L+K+1) J large
  rw [show (4:ℕ)=2^2 by decide,←pow_mul] at growth
  have low : 2^(K+1)*3^J≤2^(2*(J-L)) := by
    have h : 2^(2*L)*(2^(K+1)*3^J)≤2^(2*L)*2^(2*(J-L)) := by
      calc _=2^(2*L+K+1)*3^J := by simp only [←Nat.mul_assoc,←pow_add,Nat.add_assoc]
           _≤2^(2*J) := growth
           _=2^(2*L)*2^(2*(J-L)) := by rw [←pow_add];congr 1;omega
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have comp := Nat.pow_le_pow_left (by decide : (3:ℕ)≤2^2) K
  rw [←pow_mul] at comp
  have mul := Nat.mul_le_mul_left (4*3^J) comp
  calc _≤(4*3^J)*2^(2*K) := mul
       _=(2^(K+1)*3^J)*2^(K+1) := by rw [show 2*K=K+K by omega,pow_add,pow_succ];ring
       _≤2^(2*(J-L))*2^(K+1) := Nat.mul_le_mul_right _ low
       _=2^(2*(J-L)+1)*2^K := by rw [pow_succ,pow_succ];ring

private theorem index_le (H : ℕ) : H≤3^H := by
  induction H with
  | zero => decide
  | succ h ih =>
    rw [pow_succ]
    have p : 0<3^h := by positivity
    omega

/-- No fixed additive odd excess works along an unbounded sequence of
exponents satisfying the original prior, for either rise and any word. -/
theorem unbounded_excess (K : ℕ) : ∃ H₀, ∀ H i a s b, H₀≤H →
    Prior (Q H) → (i=1 ∨ i=2) → Eligible b → b<Q H → a≤E H-2+i →
    landing s (3*b)=landing a (mers (E H-2+i)) → a+H+K<oddCount s (3*b) := by
  let N := 4*3^K
  obtain ⟨L,bounded⟩ := finite_clocks N
  refine ⟨128*N+3*(2*L+K+1)+3,?_⟩
  intro H i a s b far prior which tag small time hit
  have large : 3≤H := by omega
  obtain ⟨C⟩ := family_core H i a s b large which tag small time hit
  obtain ⟨_,unit,_,q⟩ := unit_spec H (by omega)
  have uh : 1≤U H := by omega
  have qcut : 128*N<Q H := by
    have h := index_le H
    have w := Nat.mul_le_mul_left (4*3^H) uh
    nlinarith only [w,h,q,show 128*N≤H by omega]
  have data : Records (H+1) N L (2*((H+1)-L)) := by
    intro g gp gs
    obtain ⟨t,top,root⟩ := bounded g gs (below_least prior gp (by omega))
    have n := odds_le t g
    exact ⟨t,root,by omega,by omega⟩
  have size : 4*3^K≤(N+1)*2^K := by
    have q := Nat.mul_le_mul_left (N+1) (Nat.one_le_two_pow (n:=K));dsimp [N] at *;omega
  have out := odd_exclusion (K:=K) C (by omega) data (by omega) size (time_bound (H+1) L K (by omega))
  have ex:=C.excess
  omega

theorem first_of_five (g t : ℕ) (hit : landing t g=5) :
    CollatzLatePowers.FirstHit g (t+4) ∧ oddCount (t+4) g=oddCount t g+1 := by
  have endp := clocks t 4 g
  rw [hit,show landing 4 5=1 by decide,show oddCount 4 5=1 by decide] at endp
  refine ⟨⟨endp.1,?_⟩,endp.2⟩
  intro a early one
  by_cases le : a≤t
  · have h := (clocks a (t-a) g).1
    rw [show a+(t-a)=t by omega,hit,one,(one_profile (t-a)).1] at h
    omega
  · have span : a-t≤3 := by omega
    have h := (clocks t (a-t) g).1
    rw [show t+(a-t)=a by omega,one,hit] at h
    rcases (show a-t=1 ∨ a-t=2 ∨ a-t=3 by omega) with e|e|e <;> rw [e] at h <;> norm_num [landing,shortcut] at h

theorem original_numeric {i a p e : ℕ} (C : Core 610810 i a p e) (row : i=1 ∨ i=2)
    (records : Records 610810 8736657 256 1221537) : a+610847≤p ∧ 357323≤e := by
  have x := odd_exclusion (K:=36) C (by omega) records (by decide) (by decide +kernel) (by decide +kernel)
  have y := even_exclusion (B:=357322) C (by omega) (by omega) records (by decide) (by decide +kernel) (by decide)
  have h:=C.excess;omega

theorem larger_numeric {i a p e : ℕ} (C : Core 610810 i a p e) (row : i=1 ∨ i=2)
    (records : Records 610810 223910979 358 1221498) : a+610855≤p ∧ 357327≤e := by
  have x := odd_exclusion (K:=44) C (by omega) records (by decide) (by decide +kernel) (by decide +kernel)
  have y := even_exclusion (B:=357326) C (by omega) (by omega) records (by decide) (by decide +kernel) (by decide)
  have h:=C.excess;omega

/-- For the first upper state, convergence of the small projected core
follows from its small terminal value. No smaller-tripling prior is needed. -/
theorem upper_first_unconditional (K : ℕ) : ∃ H₀, ∀ H s b, H₀≤H →
    Eligible b → b<Q H → landing s (3*b)=CollatzMixedVisitor.Y H →
    1+H+K<oddCount s (3*b) := by
  let N := 4*3^K
  obtain ⟨L,all⟩ := finite_clocks N
  refine ⟨L+3,?_⟩
  intro H s b large tag small meet
  have e : 2≤E H := by dsimp [E];omega
  have facts := CollatzMixedVisitor.shape H (by omega)
  have pow : 2^(E H)=4*2^(E H-2) := by
    conv_lhs => rw [show E H=2+(E H-2) by omega,pow_add]
    rfl
  have mer : mers (E H)=3*Q H := by rw [mers,pow,facts.1,facts.2.1];omega
  have actual : landing s (3*b)=landing 1 (mers (E H-2+2)) := by
    rw [show E H-2+2=E H by omega,mer];exact meet
  obtain ⟨C⟩ := family_core H 2 1 s b (by omega) (Or.inr rfl) tag small (by omega) actual
  by_contra! counter
  have ex := C.excess
  have sz := grow C.g 4 C.k K (by omega) (by simpa only [Nat.mul_comm C.g] using core_size C)
  have gp : C.g≤N := by
    have fit := Nat.mul_le_mul_left (N+1) (Nat.one_le_two_pow (n:=K))
    have u : C.g*2^K<(N+1)*2^K := by dsimp [N] at fit ⊢;omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right u)
  have last := C.last_evens
  have hi := C.high
  have low := C.low
  have small_end : C.c=3 ∨ C.c=10 ∨ C.c=11 := by
    rcases (show C.l=0 ∨ C.l=1 by omega) with h|h <;> rw [h] at hi low <;> norm_num at hi low <;> omega
  have good : Good C.c := by
    have reach (x t : ℕ) (h : landing t x=1) : Good x := (landing_good t x).mpr (h.symm ▸ good_one)
    rcases small_end with h|h|h <;> rw [h]
    · exact reach 3 5 (by decide)
    · exact reach 10 5 (by decide)
    · exact reach 11 10 (by decide)
  have gg := (landing_good C.t C.g).mpr (C.hit.symm ▸ good)
  obtain ⟨tau,tb,rt⟩ := all C.g gp gg
  have oc := odds_le tau C.g
  have impossible := (cycle_cost C (by decide) tau rt (by omega)).1
  omega

#print axioms cycle_cost
#print axioms odd_exclusion
#print axioms even_exclusion
#print axioms unbounded_excess
#print axioms first_of_five
#print axioms original_numeric
#print axioms larger_numeric
#print axioms upper_first_unconditional
end CollatzMixedExcess
