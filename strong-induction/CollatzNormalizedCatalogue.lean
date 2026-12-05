import CollatzPostRiseExample

/-! Certification of every earlier normalized Mersenne path under the
strictly smaller tripling prior, and an ordinary one-block source switch. -/
namespace CollatzNormalizedCatalogue
open CollatzStrongInduction CollatzExactDepth CollatzLatePowers
open CollatzPostRise CollatzPostRiseSources CollatzTriplingCertificate
open CollatzForcedTransfer

set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev X := CollatzPostRiseExample.native

theorem normal_arrival (j : ℕ) : landing (2*j+3) (mers (2*j))=X j := by
  have md := (by decide : 9 ≡ 1 [MOD 8]).pow j
  change 9^j%8=1^j%8 at md
  rw [one_pow] at md
  change 9^j%8=1 at md
  let w := 9^j/8
  have rep := Nat.mod_add_div (9^j) 8
  rw [md] at rep
  change 1+8*w=9^j at rep
  have native : X j=w := by
    change (9^j-1)/8=w
    rw [←rep]; omega
  have run := (CollatzMersenneShadow.climb (2*j) 1 (by decide)).1
  simp only [Nat.mul_one] at run
  rw [(clocks (2*j) 3 _).1]
  dsimp only [mers]; rw [run,pow_mul,show (3:ℕ)^2=9 by decide,←rep,native]
  simp only [landing,shortcut]; split_ifs <;> omega

theorem triple_switch (a : ℕ) (pos : 0<a) :
    landing 3 (3*(8*a-1))=9*a-1 ∧ landing 2 (4*a-1)=9*a-1 := by
  simp only [landing,shortcut]; split_ifs <;> omega

private theorem paired_good (d : ℕ) (size : 2≤d) (ev : d%2=0) :
    Good (mers (d-1)) → Good (mers d) := by
  intro g
  obtain ⟨left,right⟩ := adjacent_even d size ev
  exact any_meeting g (right.trans left.symm)

private theorem split_power (e d : ℕ) (fit : d≤e) : 2^e=2^d*2^(e-d) := by
  rw [←pow_add,show d+(e-d)=e by omega]

private theorem six_back (H : ℕ) (pos : 1≤H) (prior : Prior (Q H)) : Good (mers (E H-6)) := by
  let t := 3^(H-1)-1
  have hp : 0<3^(H-1) := by positivity
  have exp : E H=6*t+8 := by
    have power : 3^H=3^(H-1)*3 := by nth_rw 1 [show H=(H-1)+1 by omega]; rw [pow_succ]
    dsimp only [E,t]; rw [power]; omega
  let b := CollatzTriplingDescent.Q t
  obtain ⟨base,tag,_,gb⟩ := CollatzTriplingDescent.family t
  change 3*b+1=2^(6*t+2) at base
  have tr : 3*b=mers (E H-6) := by
    dsimp only [mers]; rw [exp,show 6*t+8-6=6*t+2 by omega]; omega
  have size : b<Q H := by
    change b<(2^(E H)-1)/3
    rw [exp,show 6*t+8=(6*t+2)+6 by omega,pow_add 2 (6*t+2)]; omega
  rw [←tr]; exact prior b size tag gb

/-- The three-step switch is permitted at M_(e-3) itself. -/
theorem four_back (H : ℕ) (large : 2≤H) (prior : Prior (Q H)) (base : Good (mers (E H-3))) :
    let e := E H
    mers (e-3)%6=1 ∧ mers (e-3)<Q H ∧
      landing 3 (3*mers (e-3))=landing 2 (mers (e-4)) ∧ Good (mers (e-4)) := by
  intro e
  have powH := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) large
  have e6 : 6≤e := by dsimp only [e,E]; omega
  have ev : e%2=0 := by dsimp only [e,E]; omega
  let a := 2^(e-6)
  have ap : 0<a := by dsimp only [a]; positivity
  have low : 2^(e-4)=4*a := by
    rw [show e-4=2+(e-6) by omega,pow_add 2 2]; rfl
  have high : 2^(e-3)=8*a := by
    rw [show e-3=3+(e-6) by omega,pow_add 2 3]; rfl
  let r := (e-4)/2
  have ix : e-3=2*r+1 := by dsimp only [r]; omega
  have mr := (((by decide : 2^2 ≡ 1 [MOD 3]).pow r).mul_right 2)
  have r3 : 2^(e-3)%3=2 := by
    rw [ix,pow_succ,pow_mul]; simpa only [Nat.ModEq,one_pow,one_mul] using mr
  have tag : mers (e-3)%6=1 := by dsimp only [mers]; rw [high] at r3 ⊢; omega
  have bound : mers (e-3)<Q H := by
    change 2^(e-3)-1<(2^e-1)/3
    conv_rhs => rw [split_power e 3 (by omega)]
    rw [high]; omega
  have eq : landing 3 (3*mers (e-3))=landing 2 (mers (e-4)) := by
    dsimp only [mers]; rw [low,high]
    exact (triple_switch a ap).1.trans (triple_switch a ap).2.symm
  exact ⟨tag,bound,eq,any_meeting (prior _ bound tag base) eq.symm⟩

/-- The only local input needed for the catalogue is the preceding odd
Mersenne. In the small finite cases it can also be supplied by direct replay. -/
theorem catalogue_from_previous (H : ℕ) (large : 2≤H) (prior : Prior (Q H))
    (prev : Good (mers (E H-3))) (j : ℕ) (pos : 1≤j) (small : j<3^H+1) : Good (X j) := by
  let e := E H
  have ph := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) large
  have e9 : 9≤e := by dsimp only [e,E]; omega
  have ev : e%2=0 := by dsimp only [e,E]; omega
  have before : 2*j<e := by dsimp only [e,E]; omega
  have gm : Good (mers (2*j)) := by
    by_cases top : 2*j=e-2
    · rw [top]
      apply paired_good _ (by omega) (by omega)
      rwa [show e-2-1=e-3 by omega]
    by_cases next : 2*j=e-4
    · rw [next]; exact (four_back H large prior prev).2.2.2
    by_cases six : 2*j=e-6
    · rw [six]; exact six_back H (by omega) prior
    have le : 2*j-1≤e-9 := by omega
    have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le
    have cutoff : 128*mers (2*j-1)<Q H := by
      change 128*(2^(2*j-1)-1)<(2^e-1)/3
      rw [split_power e 9 e9]
      have qp : 0<2^(e-9) := by positivity
      omega
    have np := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤2*j-1 by omega)
    exact paired_good (2*j) (by omega) (by omega)
      (below_least prior (by dsimp only [mers]; omega) cutoff)
  have g := (landing_good (2*j+3) _).mp gm
  rwa [normal_arrival] at g

theorem catalogue (H : ℕ) (large : 11≤H) (prior : Prior (Q H))
    (j : ℕ) (pos : 1≤j) (small : j<3^H+1) : Good (X j) :=
  catalogue_from_previous H (by omega) prior (preceding_pair H large prior).2.2.2.1 j pos small

/-- An observed upper state 3^m*w-1 can be certified with a proper cofactor
whose lower path reaches a known good w. No parity assumption on w is needed. -/
theorem ordinary_block {q w m : ℕ} (prior : Prior q) (pw : 0<w) (pm : 0<m)
    (tag : (2^m*w)%9=4) (size : 2^m*w<3*q+1) (gw : Good w) :
    let b := (2^m*w-1)/3
    b<q ∧ b%6=1 ∧ landing m b=w ∧ Good (3*b) ∧ landing m (3*b)=3^m*w-1 := by
  intro b
  have ev : (2^m*w)%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have val : 0<2^m*w := by positivity
  have h : 3*b+1=2^m*w ∧ b%6=1 ∧ b<q := by dsimp only [b]; omega
  obtain ⟨lo,hi⟩ := cofactor_block (Nat.odd_iff.mpr (show b%2=1 by have := h.2.1; omega)) pw pm h.1
  have gb := (landing_good m b).mpr (lo.symm ▸ gw)
  exact ⟨h.2.2,h.2.1,lo,prior _ h.2.2 h.2.1 gb,hi⟩

theorem ordinary_iff {q x : ℕ} (hq : 1<q) (prior : Prior q) :
    Good x ↔ ∃ b, b<q ∧ b%6=1 ∧ Good b ∧ ∃ a c, landing a x=landing c (3*b) := by
  constructor
  · intro gx
    have g3 := prior 1 hq (by decide) good_one
    exact ⟨1,hq,by decide,good_one,(eventual_meeting_iff g3).mp gx⟩
  · rintro ⟨b,le,tag,gb,a,c,meet⟩
    exact any_meeting (prior b le tag gb) meet

end CollatzNormalizedCatalogue
