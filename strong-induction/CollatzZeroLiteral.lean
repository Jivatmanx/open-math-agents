import CollatzZeroArms

namespace CollatzZeroLiteral
open CollatzStrongInduction CollatzExactDepth CollatzZero CollatzZeroArms CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem normalize (k : ℕ) : landing 3 (9^k-1)=X k := by
  have rep := (CollatzFirstCrossing.native_form k).symm
  change 9^k=8*X k+1 at rep
  rw [show 9^k-1=2^3*X k by omega,halves]

private theorem direct (H D W g j : ℕ) (big : 3≤H) (odd : W%2=1)
    (form : A (m H)=pole H+2^(D+3)*W) (exponent : 2*(m H)+2-g=2*j)
    (hit : landing (D+4) (B (m H) g 1)=(3*W+1)/2) :
    landing (D+1) (Z (m H))=landing (D+1) (X j) := by
  have target := (exact_prefix H D W big odd form).2
  have a : landing (D+1) (Z (m H))=(3*W+1)/2 := by
    rw [(clocks D 1 _).1,target]; change shortcut W=_
    rw [shortcut,if_neg (by omega)]
  have normal : landing 3 (B (m H) g 1)=X j := by
    rw [B,exponent,pow_mul]; exact normalize j
  have c := (clocks 3 (D+1) (B (m H) g 1)).1
  rw [show 3+(D+1)=D+4 by omega,normal,hit] at c
  exact a.trans c

theorem four_literal_strata (H D W : ℕ) (big : 3≤H) (odd : W%2=1)
    (form : A (m H)=pole H+2^(D+3)*W)
    (choice : (H%2=0 ∧ D=8) ∨ (H%2≠0 ∧ (D=4 ∨ D=7 ∨ D=9))) :
    ∃ j, 0<j ∧ 2*j+9≤h H ∧ D+1≤2*h H ∧
      landing (D+1) (Z (m H))=landing (D+1) (X j) := by
  have f := family H big
  rcases choice with ⟨ev,e⟩|⟨od,e⟩
  · subst D
    refine ⟨m H-1,by omega,by omega,by omega,direct H 8 W 4 _ big odd form (by omega) ?_⟩
    rw [pole,if_pos ev] at form; exact even8 _ _ f.1 odd form
  · rcases e with e|e|e <;> subst D
    · refine ⟨m H+1,by omega,by omega,by omega,direct H 4 W 0 _ big odd form (by omega) ?_⟩
      rw [pole,if_neg od] at form; exact odd4 _ _ f.1 odd form
    · refine ⟨m H,by omega,by omega,by omega,direct H 7 W 2 _ big odd form (by omega) ?_⟩
      rw [pole,if_neg od] at form; exact odd7 _ _ f.1 odd form
    · refine ⟨m H-1,by omega,by omega,by omega,direct H 9 W 4 _ big odd form (by omega) ?_⟩
      rw [pole,if_neg od] at form; exact odd9 _ _ f.1 odd form

#print axioms four_literal_strata
end CollatzZeroLiteral
