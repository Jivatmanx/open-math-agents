import CollatzFinalFirst

/-! Exact second exit on `H = 57 mod 64`. At `t = r-3` the target is odd
and has had two odd departures. A rational orbit ending at one with the
indicated count certifies every exponent with this exact exit depth. -/
namespace CollatzQuadraticExit
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue CollatzPostRise
open CollatzTriplingCertificate CollatzFinalSigned CollatzFinalLift CollatzFinalRows
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem arithmetic (H : ℕ) : 3^(E H+2)+1111=8*(9*X (K H)+140) := by
  have hh : E H=2*K H := by dsimp [E,K]; omega
  rw [hh,pow_add,pow_mul,show (3:ℕ)^2=9 by decide,←CollatzFirstCrossing.native_form]
  ring

theorem minimum (H t w : ℕ) (tag : H%64=57) (odd : w%2=1)
    (eq : 9*X (K H)+140=2^t*w) : 8≤t := by
  have m := CollatzFinalMod.residue 5 57 H 212 tag (by decide) (by decide +kernel)
  change X (K H)%256=212 at m
  have mult : 2^t*w=256*(9*(X (K H)/256)+8) := by omega
  by_contra! lt
  interval_cases t <;> norm_num at mult <;> omega

def denom (d : ℕ) : ℤ := 9*den d
def numerator (d : ℕ) : ℤ := -9*(X d:ℤ)-140
def Pass (t d : ℕ) := atS (denom d) t (numerator d)=denom d ∧
  count (denom d) t (numerator d)=2*d+3
instance (t d : ℕ) : Decidable (Pass t d) := by unfold Pass; infer_instance

theorem visitor (k d t w : ℕ) (fit : d≤k) (form : 9*X k+140=2^t*w) :
    denom d*(landing t (X (k-d)):ℤ)=atS (denom d) t (numerator d)+
      3^(count (denom d) t (numerator d))*(w:ℤ) ∧
    oddCount t (X (k-d))=count (denom d) t (numerator d) := by
  have tr := translate (k-d) d
  rw [Nat.sub_add_cancel fit] at tr
  rw [tr] at form
  have f := congrArg (fun x : ℕ => (x:ℤ)) form
  push_cast at f
  apply lift _ _ _ _ _ (by rw [denom,Int.mul_emod,den_odd]; decide)
  dsimp [denom,den,numerator]
  nlinarith only [f]

private theorem zeros (s : ℕ) : atS 9 s 0=0 ∧ count 9 s 0=0 := by
  induction s with
  | zero => decide
  | succ s ih => simpa [atS,count,step,bit] using ih

theorem exit (k t w : ℕ) (large : 8≤t) (form : 9*X k+140=2^t*w) :
    landing t (X k)=w ∧ oddCount t (X k)=2 := by
  have a := visitor k 0 t w (by omega) form
  change (9:ℤ)*(landing t (X (k-0)):ℤ)=atS 9 t (-140)+3^(count 9 t (-140))*(w:ℤ) ∧
    oddCount t (X (k-0))=count 9 t (-140) at a
  have v := compose 9 (-140) 8 (t-8)
  rw [show atS 9 8 (-140)=0 by decide,show count 9 8 (-140)=2 by decide,
    (zeros (t-8)).1,(zeros (t-8)).2,show 8+(t-8)=t by omega] at v
  rw [Nat.sub_zero,v.1,v.2] at a
  norm_num at a
  exact ⟨by omega,a.2⟩

theorem stop (k t w d : ℕ) (fit : d≤k) (large : 8≤t) (odd : w%2=1)
    (form : 9*X k+140=2^t*w) (cert : Pass t d) : BalancedAt k d (t+1) := by
  obtain ⟨s,p⟩ := visitor k d t w fit form
  have powid : (3:ℤ)^(2*d+3)=denom d*3 := by rw [denom,den_pow,pow_add]; ring
  rw [cert.1,cert.2,powid] at s
  have eq : denom d*(landing t (X (k-d)):ℤ)=denom d*(3*(w:ℤ)+1) := by rw [s]; ring
  have nz : denom d≠0 := by dsimp [denom,den]; positivity
  have prev : landing t (X (k-d))=3*w+1 := by exact_mod_cast mul_left_cancel₀ nz eq
  obtain ⟨x,y⟩ := exit k t w large form
  obtain ⟨c0,n0⟩ := clocks t 1 (X k)
  obtain ⟨c1,n1⟩ := clocks t 1 (X (k-d))
  rw [x] at c0 n0
  rw [prev] at c1 n1
  have same : landing 1 w=landing 1 (3*w+1) := by
    change shortcut w=shortcut (3*w+1)
    rw [shortcut,if_neg (by omega),shortcut,if_pos (by omega)]
  rw [y,show oddCount 1 w=1 by change w%2+0=1; omega] at n0
  rw [p,cert.2,show oddCount 1 (3*w+1)=0 by change (3*w+1)%2+0=0; omega] at n1
  exact ⟨c0.trans (same.trans c1.symm),by omega⟩

theorem deadline (H t w d : ℕ) (tag : H%64=57) (fit : d<K H) (low : 5≤d)
    (odd : w%2=1) (form : 9*X (K H)+140=2^t*w) (cert : Pass t d) :
    BalancedAt (K H) d (t+H^2) ∧ (Prior (Q H) → Good (3*Q H)) := by
  have hb := Nat.mod_le H 64
  rw [tag] at hb
  have m := stop (K H) t w d (by omega) (minimum H t w tag odd form) odd form cert
  have big : 1≤H^2 := by
    have hp : 0<H := by omega
    exact Nat.succ_le_of_lt (pow_pos hp 2)
  exact ⟨later (by omega) m, fun prior => (q_target H (by omega)).mpr
    (source_good H d _ (by omega) low fit m prior)⟩

theorem depth28 : Pass (28-3) 5 := by decide +kernel
theorem depth42 : Pass (42-3) 7 ∧ Pass (42-3) 8 := by decide +kernel
theorem depth90 : Pass (90-3) 18 := by decide +kernel
theorem depth92 : Pass (92-3) 22 := by decide +kernel

/-- Delaying any of the odd positions only increases the affine offset. -/
theorem minimum_offset (t x : ℕ) :
    3^(oddCount t x)≤CollatzPowers.offset t x+2^(oddCount t x) := by
  induction t generalizing x with
  | zero => simp [oddCount,CollatzPowers.offset]
  | succ t ih =>
    let j := oddCount t (shortcut x)
    let v := CollatzPowers.offset t (shortcut x)
    have bound : 3^j≤v+2^j := ih (shortcut x)
    change 3^(x%2+j)≤3^j*(x%2)+2*v+2^(x%2+j)
    rcases Nat.mod_two_eq_zero_or_one x with even|odd
    · rw [even,Nat.zero_add,Nat.mul_zero,Nat.zero_add]; omega
    · rw [odd,pow_add,pow_add]; norm_num; omega

private theorem word_form (k t : ℕ) :
    8*(2^t*landing t (X k))+3^(oddCount t (X k))=
      3^(2*k+oddCount t (X k))+8*CollatzPowers.offset t (X k) := by
  rw [CollatzPowers.affine,pow_add,pow_mul,show (3:ℕ)^2=9 by decide,
    ←CollatzFirstCrossing.native_form]
  ring

/-- The exact monotone integer filter 7*3^j-8*2^j <= 8*C-3^p. -/
theorem gap_ceiling (k d t : ℕ) (fit : d≤k) (hit : BalancedAt k d t) :
    let p := oddCount t (X k)
    let j := p+2*d
    7*3^j+3^p≤8*CollatzPowers.offset t (X k)+8*2^j := by
  intro p j
  have v : oddCount t (X (k-d))=j := by
    have counts := hit.2
    dsimp [j,p]
    omega
  have exp : 2*(k-d)+j=2*k+oddCount t (X k) := by dsimp [j,p]; omega
  have a := word_form k t
  have b := word_form (k-d) t
  have bound := minimum_offset t (X (k-d))
  rw [hit.1] at a
  rw [v,exp] at b
  rw [v] at bound
  dsimp only [p]
  omega

#print axioms deadline
#print axioms gap_ceiling
end CollatzQuadraticExit
