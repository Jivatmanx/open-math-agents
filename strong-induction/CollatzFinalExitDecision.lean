import CollatzFinalInstant

namespace CollatzFinalExitDecision
open CollatzStrongInduction CollatzExactDepth CollatzFinalSigned CollatzFinalLift
open CollatzFinalParent CollatzFinalInstant CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem escape (D c : ℤ) (odd : D%2=1) (pos : 0<D) (inside : -D<3*c)
    (nonzero : c≠0) (t : ℕ) : atS D t c≠0 := by
  induction t generalizing c with
  | zero => exact nonzero
  | succ t ih =>
    change atS D t (step D c)≠0
    apply ih
    · unfold step; split <;> omega
    · unfold step; split <;> omega

theorem nonzero_seed (d t : ℕ) (dp : 0<d) : atS (D d) t (num d)≠0 := by
  have pos : 0<den d := by dsimp [den]; positivity
  have od : D d%2=1 := by rw [D,Int.mul_emod,den_odd];decide
  have eq := CollatzFirstCrossing.native_form d
  have value := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast at value
  have hp := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) (show 1≤d by omega)
  have positive : 1≤X d := by omega
  apply escape _ _ od (by dsimp [D];omega)
  · dsimp [D,den,num];omega
  · dsimp [num];omega

theorem no_prefix (H ell z d t : ℕ) (tag : H%32=25) (fit : d≤K H) (dp : 0<d)
    (odd : z%2=1) (form : 3*w H-1=2^ell*z) (time : t≤ell+5) :
    ¬BalancedAt (K H) d t := by
  intro m
  obtain ⟨eq,grade⟩ := later time m
  obtain ⟨_,_,exitEq,_,cnt⟩ := exit H ell z tag odd form
  rw [Nat.add_comm 5 ell] at exitEq cnt
  rw [exitEq] at eq;rw [cnt] at grade
  obtain ⟨l,p⟩ := source_lift H ell z d tag fit odd form
  rw [←eq,←p,←grade] at l
  have coeff : (3:ℤ)^(2*d+1)=D d := by rw [D,den_pow,pow_succ];ring
  rw [coeff] at l
  exact nonzero_seed d _ dp (by linarith only [l])

theorem at_next_iff (H ell z d : ℕ) (tag : H%32=25) (fit : d<K H) (dp : 0<d)
    (odd : z%2=1) (form : 3*w H-1=2^ell*z) :
    BalancedAt (K H) d (ell+6) ↔ Instant ell d := by
  refine ⟨?_,fun h => (stop H ell z d tag fit odd form h).2.2⟩
  rintro ⟨hit,grade⟩
  obtain ⟨_,_,ez,_,cnt⟩ := exit H ell z tag odd form
  rw [Nat.add_comm 5 ell] at ez cnt
  obtain ⟨v,p⟩ := source_lift H ell z d tag (by omega) odd form
  let y := landing (ell+5) (X (K H-d))
  let o := oddCount (ell+5) (X (K H-d))
  have c1 := clocks (ell+5) 1 (X (K H))
  have c2 := clocks (ell+5) 1 (X (K H-d))
  rw [ez,cnt] at c1
  change _=landing 1 y ∧ _=o+oddCount 1 y at c2
  rw [c1.1,c2.1] at hit
  rw [c1.2,c2.2,show oddCount 1 z=1 by change z%2+0=1;omega] at grade
  change shortcut z=shortcut y at hit
  by_cases yo : y%2=1
  · have equal : z=y := by
      rw [shortcut,if_neg (by omega),shortcut,if_neg (by omega)] at hit;omega
    have oeq : oddCount 1 y=1 := by change y%2+0=1;omega
    rw [oeq] at grade
    exact False.elim (no_prefix H ell z d (ell+5) tag (by omega) dp odd form (by omega)
      ⟨ez.trans equal,by change 2*d+oddCount (ell+5) (X (K H))=o; rw [cnt];omega⟩)
  · have ye : y=3*z+1 := by
      rw [shortcut,if_neg (by omega),shortcut,if_pos (by omega)] at hit;omega
    have oeq : oddCount 1 y=0 := by change y%2+0=0;omega
    rw [oeq] at grade
    change o=count (D d) (ell+5) (num d) at p
    have oddnum : count (D d) (ell+5) (num d)=2*d+2 := by omega
    have coeff : (3:ℤ)^(2*d+2)=3*D d := by rw [D,den_pow,pow_add];ring
    change D d*(y:ℤ)=_ at v
    rw [ye,oddnum,coeff] at v;push_cast at v
    exact ⟨by nlinarith only [v],oddnum⟩

end CollatzFinalExitDecision
