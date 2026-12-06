import CollatzCrestTools
/-! Project an incoming path to an integral trajectory at the half-rise anchor 2. -/
namespace CollatzHalfShadow
open CollatzStrongInduction CollatzExactDepth
set_option autoImplicit false
set_option maxHeartbeats 4500000

private theorem bounds (t y : ℕ) :
    3^(oddCount t y)*(y+1)≤2^t*(landing t y+1) ∧
    2^t*(landing t y+1)≤3^(oddCount t y)*(y+2^(t-oddCount t y)) := by
  induction t generalizing y with
  | zero => simp [landing,oddCount]
  | succ t ih =>
    let z := shortcut y
    let p := oddCount t z
    obtain ⟨lo,hi⟩ := ih z
    change 3^p*(z+1)≤2^t*(landing t z+1) at lo
    change 2^t*(landing t z+1)≤3^p*(z+2^(t-p)) at hi
    have pt : p≤t := CollatzRunVisitors.odds_le t z
    change 3^(y%2+p)*(y+1)≤2^(t+1)*(landing t z+1) ∧
      2^(t+1)*(landing t z+1)≤3^(y%2+p)*(y+2^(t+1-(y%2+p)))
    by_cases even : y%2=0
    · have eq : 2*z=y := by dsimp [z,shortcut]; rw [if_pos even]; omega
      rw [even,Nat.zero_add,show t+1-p=(t-p)+1 by omega,pow_succ 2 t,pow_succ 2 (t-p)]
      constructor <;> nlinarith only [lo,hi,congrArg (fun a : ℕ => 3^p*a) eq,Nat.zero_le (3^p)]
    · have odd : y%2=1 := by omega
      have eq : 2*z=3*y+1 := by dsimp [z,shortcut]; rw [if_neg even]; omega
      rw [odd,show 1+p=p+1 by omega,pow_succ 3 p,pow_succ 2 t,show t+1-(p+1)=t-p by omega]
      have spare := Nat.mul_le_mul_left (3^p) (Nat.one_le_two_pow (n:=t-p))
      constructor <;> nlinarith only [lo,hi,congrArg (fun a : ℕ => 3^p*a) eq,spare]

private theorem strict_lower (t y : ℕ) (ev : oddCount t y<t) :
    3^(oddCount t y)*(y+1)<2^t*(landing t y+1) := by
  induction t generalizing y with
  | zero => simp [oddCount] at ev
  | succ t ih =>
    let z := shortcut y
    let p := oddCount t z
    change y%2+p<t+1 at ev
    change 3^(y%2+p)*(y+1)<2^(t+1)*(landing t z+1)
    by_cases even : y%2=0
    · have eq : 2*z=y := by dsimp [z,shortcut]; rw [if_pos even]; omega
      have lo := (bounds t z).1
      change 3^p*(z+1)≤2^t*(landing t z+1) at lo
      have pp : 0<3^p := by positivity
      rw [even,Nat.zero_add,pow_succ]
      nlinarith only [lo,congrArg (fun a : ℕ => 3^p*a) eq,pp]
    · have odd : y%2=1 := by omega
      have eq : 2*z=3*y+1 := by dsimp [z,shortcut]; rw [if_neg even]; omega
      have lt : oddCount t z<t := by change p<t; omega
      have lo := ih z lt
      change 3^p*(z+1)<2^t*(landing t z+1) at lo
      rw [odd,pow_add,pow_one,pow_succ]
      nlinarith only [lo,congrArg (fun a : ℕ => 3^p*a) eq]

theorem tail (a z S : ℕ) (hit : 2^a*(landing a z+1)=3^a*S) :
    let e := a-oddCount a z
    z+1≤3^e*S ∧ 3^e*S≤z+2^e ∧ (0<e → z+1<3^e*S) := by
  intro e
  let p := oddCount a z
  have le : p≤a := CollatzRunVisitors.odds_le _ _
  have product : 3^a=3^p*3^e := by rw [←pow_add,show p+e=a by dsimp [p,e]; omega]
  rw [product,Nat.mul_assoc] at hit
  obtain ⟨lo,hi⟩ := bounds a z
  rw [hit] at lo hi
  have pp : 0<(3:ℕ)^p := by positivity
  refine ⟨Nat.le_of_mul_le_mul_left lo pp,Nat.le_of_mul_le_mul_left hi pp,?_⟩
  intro pos
  have lt : oddCount a z<a := by dsimp [e] at pos; omega
  have extra := strict_lower a z lt
  rw [hit] at extra
  exact (Nat.mul_lt_mul_left pp).mp extra

private theorem tube (t y z : ℕ) (bound : y≤2^t*z) : landing t y≤3^(oddCount t y)*z := by
  induction t generalizing y z with
  | zero => simpa [landing,oddCount] using bound
  | succ t ih =>
    rw [show 2^(t+1)*z=2*(2^t*z) by rw [pow_succ]; ring] at bound
    by_cases even : y%2=0
    · have next : shortcut y≤2^t*z := by rw [shortcut,if_pos even]; omega
      simpa [landing,oddCount,even] using ih (shortcut y) z next
    · have odd : y%2=1 := by omega
      have next : shortcut y≤2^t*(3*z) := by rw [shortcut,if_neg even]; nlinarith only [bound,
        (show 3*y+1=2*((3*y+1)/2) by omega),(show y+1≤2*(2^t*z) by omega)]
      have out := ih (shortcut y) (3*z) next
      rw [landing,oddCount,odd,pow_add]; nlinarith only [out]

theorem projection (H S y d a : ℕ) (size : 2<S) (ternary : 3^(H+1)∣S-2)
    (ev : S%2=0) (head : y%6=3) (hit : 2^a*(landing (d+a) y+1)=3^a*S)
    (budget : oddCount (d+a) y≤a+H) :
    ∃ w V E : ℕ, 0<w ∧ w%6=3 ∧ y=w+2^d*V ∧
      3^(oddCount d w)*V=3^E*(S-2) ∧ (w+1)*S≤2*(y+1) ∧
      2*3^E≤landing d w+2^E ∧ landing d w+1≤2*3^E ∧
      (0<E → landing d w+1<2*3^E) := by
  let z := landing d y
  let p := oddCount d y
  let v := oddCount a z
  let E := a-v
  obtain ⟨eq,ct⟩ := clocks d a y
  change landing (d+a) y=landing a z at eq
  change oddCount (d+a) y=p+v at ct
  rw [eq] at hit
  obtain ⟨up,down,strict⟩ := tail a z S hit
  change z+1≤3^E*S at up
  change 3^E*S≤z+2^E at down
  change 0<E → z+1<3^E*S at strict
  have pv : v≤a := CollatzRunVisitors.odds_le _ _
  have lim : p≤E+H := by dsimp only [E]; omega
  obtain ⟨Z,hZ⟩ := ternary
  let V := 3*(3^(E+H-p)*Z)
  have multiple : 3^p*V=3^E*(S-2) := by
    rw [hZ,pow_succ]
    dsimp only [V]
    have alg : 3^p*3^(E+H-p)=3^E*3^H := by rw [←pow_add,←pow_add,show p+(E+H-p)=E+H by omega]
    nlinarith only [congrArg (fun n : ℕ => n*(3*Z)) alg]
  have zev : Z%2=0 := by
    have od := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=H+1))
    have rr := congrArg (fun x : ℕ => x%2) hZ
    change (S-2)%2=(3^(H+1)*Z)%2 at rr
    rw [Nat.mul_mod,od] at rr; omega
  have V2 : V%2=0 := by simp [V,Nat.mul_mod,zev]
  have V3 : V%3=0 := by simp [V]
  have offset : 3^E*S=3^E*(S-2)+2*3^E := by
    nth_rw 1 [show S=(S-2)+2 by omega]; ring
  have tw := Nat.pow_le_pow_left (by decide : 2≤3) E
  have pp : 0<3^p := by positivity
  have ep : 0<3^E := by positivity
  have positive : 2^d*V<y := by
    by_contra! short
    have bound := tube d y V short
    change z≤3^p*V at bound; omega
  let w := y-2^d*V
  have rep : y=w+2^d*V := by dsimp [w]; omega
  have counts : oddCount d w=p := by
    calc
      oddCount d w=oddCount d (w+2^d*V) := (CollatzPowers.count_cylinder _ _ _).symm
      _=p := congrArg (oddCount d) rep.symm
  have repr : z=landing d w+3^E*(S-2) := by
    change landing d y=_
    rw [rep,landing_cylinder,counts,multiple]
  have w2 : w%2=1 := by
    have rr := congrArg (fun z : ℕ => z%2) rep
    change y%2=(w+2^d*V)%2 at rr
    rw [Nat.add_mod,Nat.mul_mod _ V,V2] at rr; omega
  have w3 : w%3=0 := by
    have rr := congrArg (fun z : ℕ => z%3) rep
    change y%3=(w+2^d*V)%3 at rr
    rw [Nat.add_mod,Nat.mul_mod _ V,V3] at rr; omega
  have top : landing d w+1≤2*3^E := by omega
  have base := (bounds d w).1
  rw [counts] at base
  have step := base.trans (Nat.mul_le_mul_left (2^d) top)
  have price : (w+1)*(S-2)≤2*(2^d*V) := by
    refine Nat.le_of_mul_le_mul_left ?_ pp
    calc
      3^p*((w+1)*(S-2))=(3^p*(w+1))*(S-2) := by ring
      _ ≤ (2^d*(2*3^E))*(S-2) := Nat.mul_le_mul_right (S-2) step
      _ = 3^p*(2*(2^d*V)) := by
        rw [show (2^d*(2*3^E))*(S-2)=(2*2^d)*(3^E*(S-2)) by ring,←multiple]; ring
  refine ⟨w,V,E,by dsimp [w]; omega,by omega,rep,by rw [counts,multiple],?_,by omega,top,?_⟩
  · calc
      (w+1)*S=(w+1)*(S-2)+2*(w+1) := by nth_rw 1 [show S=(S-2)+2 by omega]; ring
      _ ≤ 2*(2^d*V)+2*(w+1) := by omega
      _ = 2*(y+1) := by rw [rep]; ring
  · intro positiveE; have := strict positiveE; omega

end CollatzHalfShadow
