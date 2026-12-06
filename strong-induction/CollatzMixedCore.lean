import CollatzMixedVisitor

/-! A finite positive trajectory left by an arbitrary visitor to either rise. -/
namespace CollatzMixedCore
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzCrest
open CollatzTriplingCertificate CollatzMixedVisitor CollatzRunVisitors
set_option autoImplicit false
set_option maxHeartbeats 3200000

structure Core (J i a P E : ℕ) where
  k : ℕ
  t : ℕ
  l : ℕ
  g : ℕ
  c : ℕ
  gp : 0<g
  excess : P=a+J+k
  last_evens : l≤a
  evens : t≤E+J
  hit : landing t g=c
  odd : oddCount t g=J+l
  low : 2^i*3^l≤c+2^l
  high : c<2^i*3^l
  scale : 2^(t+i)*2^k<4*3^k*3^J
  gbound : 3^J*g<2^(t+i)

private theorem growth (t x : ℕ) : 2^(oddCount t x)*(landing t x+1)≤3^(oddCount t x)*(x+1) := by
  induction t generalizing x with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let p := oddCount t (shortcut x)
    have tail : 2^p*(landing t (shortcut x)+1)≤3^p*(shortcut x+1) := ih _
    change 2^(x%2+p)*(landing t (shortcut x)+1)≤3^(x%2+p)*(x+1)
    rcases Nat.mod_two_eq_zero_or_one x with ev|od
    · have one : shortcut x+1≤x+1 := by rw [shortcut,if_pos ev];omega
      rw [ev,Nat.zero_add];exact tail.trans (Nat.mul_le_mul_left _ one)
    · have one : 2*(shortcut x+1)=3*(x+1) := by rw [shortcut,if_neg (by omega)];omega
      rw [od,pow_add,pow_add];nlinarith only [Nat.mul_le_mul_left 2 tail,
        congrArg (fun n : ℕ => 3^p*n) one]

theorem extract (J i a s b u : ℕ) (ip : 1 ≤ i) (_up : 0<u)
    (size : b+1<4*(3^J*u)) (many : a+J≤oddCount s b)
    (target : 2^a*(landing s b+1)=3^a*(2^i*(3^J*u+1))) :
    Nonempty (Core J i a (oddCount s b) (s-oddCount s b)) := by
  let P := oddCount s b
  let k := P-(a+J)
  have total : P=a+J+k := by dsimp [k,P];omega
  have cap := odds_le s b
  have endclock := clocks (s-a) a b
  rw [show s-a+a=s by omega] at endclock
  let z := landing (s-a) b
  let l := a-oddCount a z
  have lastcut : oddCount a z+l=a := by
    have cl := odds_le a z
    dsimp [l];omega
  have hp : k≤oddCount (s-a) b := by
    have e := endclock.2
    change P=oddCount (s-a) b+oddCount a z at e
    omega
  obtain ⟨r,rc,ro⟩ := cut (s-a) b k hp
  let x := landing r b
  let t := s-a-r
  have clock : r+t=s-a := by dsimp [t];omega
  have middle := clocks r t b
  rw [clock] at middle
  have zhit : landing t x=z := middle.1.symm
  have priorCount := endclock.2
  change P=oddCount (s-a) b+oddCount a z at priorCount
  have cm := middle.2
  change oddCount (s-a) b=oddCount r b+oddCount t x at cm
  have num : oddCount t x=J+l := by omega
  let A := 2^i*3^l
  let M := 3^J*u
  have al : 2^l<A := by
    have grow := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) l
    have gain := Nat.mul_le_mul_right (3^l) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ip)
    change 2*3^l≤2^i*3^l at gain
    have positive : 0<3^l := by positivity
    exact grow.trans_lt ((show 3^l<2*3^l by omega).trans_le gain)
  have fin : 2^a*(landing a z+1)=3^a*(2^i*(M+1)) := endclock.1 ▸ target
  obtain ⟨tl,tu,_⟩ := CollatzHalfShadow.tail a z (2^i*(M+1)) fin
  change z+1≤3^l*(2^i*(M+1)) at tl
  change 3^l*(2^i*(M+1))≤z+2^l at tu
  have simpl : 3^l*(2^i*(M+1))=A*M+A := by dsimp [A];ring
  rw [simpl] at tl tu
  let c := z-A*M
  have cp : 0<c := by dsimp [c];omega
  have zform : z=A*M+c := by dsimp [c];omega
  have clow : A≤c+2^l := by omega
  have chi : c<A := by omega
  have eq : 3^(J+l)*(2^i*u)=A*M := by dsimp [A,M];rw [pow_add];ring
  have hmid : landing t x=3^(J+l)*(2^i*u)+c := by rw [eq,zhit,zform]
  obtain ⟨g,gp,hx,hit,od⟩ := project t x (2^i*u) c (J+l) cp num hmid
  have xbound : 2^(t+i)*u<x+1 := by rw [pow_add,hx];nlinarith only [gp]
  have px := growth r b
  change 2^(oddCount r b)*(x+1)≤3^(oddCount r b)*(b+1) at px
  rw [ro] at px
  have big : 2^(t+i)*2^k<4*3^k*3^J := by
    have h1 := Nat.mul_lt_mul_of_pos_left xbound (by positivity : 0<2^k)
    have h2 := Nat.mul_lt_mul_of_pos_left size (by positivity : 0<3^k)
    exact Nat.lt_of_mul_lt_mul_right (show (2^(t+i)*2^k)*u<(4*3^k*3^J)*u by nlinarith only [h1,px,h2])
  have ga := CollatzPowers.affine t g
  rw [od,hit,pow_add] at ga
  have val : 3^J*g<2^(t+i) := by
    have small := Nat.mul_lt_mul_of_pos_left chi (by positivity : 0<2^t)
    dsimp [A] at small
    exact Nat.lt_of_mul_lt_mul_right (show (3^J*g)*3^l<2^(t+i)*3^l by
      rw [pow_add];nlinarith only [ga,small,Nat.zero_le (CollatzPowers.offset t g)])
  have rk := odds_le r b
  exact ⟨⟨k,t,l,g,c,gp,total,by omega,by dsimp only [t,P] at *;omega,hit,od,clow,chi,big,val⟩⟩

theorem family_core (H i a s b : ℕ) (big : 3≤H) (row : i=1 ∨ i=2)
    (tag : Eligible b) (proper : b<Q H) (fit : a≤E H-2+i)
    (meet : landing s (3*b)=landing a (mers (E H-2+i))) :
    Nonempty (Core (H+1) i a (oddCount s (3*b)) (s-oddCount s (3*b))) := by
  have facts := shape H (by omega)
  have et : 2≤E H := by dsimp [E];omega
  have budget : 3*b+1<4*(3^(H+1)*U H) := by
    change b%6=1 at tag
    have e := facts.2.1;change 3*Q H=4*(3^(H+1)*U H)+3 at e;omega
  have many : a+H+1≤oddCount s (3*b) := by
    apply CollatzRiseVisitorBlocks.surplus H a s b big tag proper
    rcases row with r|r
    · right;rw [show E H-2+i=E H-1 by omega] at fit meet;exact ⟨fit,meet⟩
    · left;rw [show E H-2+i=E H by omega] at fit meet;exact ⟨fit,meet⟩
  have u := (unit_spec H (by omega)).2.1
  apply extract (H+1) i a s (3*b) (U H) (by omega) (by omega) budget (by omega)
  let e := E H-2+i
  have form := (climb_aux e a fit)
  have vp : 0<3^a*2^(e-a) := by positivity
  change landing s (3*b)=landing a (mers e) at meet
  rw [meet,form,Nat.sub_add_cancel vp,show 2^a*(3^a*2^(e-a))=3^a*(2^a*2^(e-a)) by ring,
    ←pow_add,show a+(e-a)=e by dsimp [e] at *;omega]
  dsimp only [e];rw [pow_add,facts.1];dsimp [D];ring
where
  climb_aux (e a : ℕ) (fit : a≤e) : landing a (mers e)=3^a*2^(e-a)-1 := by
    simpa only [CollatzRiseRoutes.U,mers,Nat.mul_one] using CollatzCrest.rise_prefix e a 1 fit (by decide)

theorem core_size {J i a P E : ℕ} (C : Core J i a P E) : 2^C.k*C.g<4*3^C.k := by
  have s := Nat.mul_lt_mul_of_pos_right C.gbound (by positivity : 0<2^C.k)
  exact Nat.lt_of_mul_lt_mul_right (show (2^C.k*C.g)*3^J<(4*3^C.k)*3^J by nlinarith only [s,C.scale])

#print axioms family_core
#print axioms core_size
end CollatzMixedCore
