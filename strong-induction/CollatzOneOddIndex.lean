import CollatzOneOddDescent
import CollatzOneOddMersenne

namespace CollatzOneOddIndex
open CollatzStrongInduction CollatzCrest CollatzPostRise CollatzNormalizedCatalogue
open CollatzOneOddDescent
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Stopped (h q m : ℕ) :=
  (∃ a, a≤2*h ∧ 0<landing a (X m-2) ∧ 128*landing a (X m-2)<q) ∨
  (∃ k a b, 0<k ∧ 2*k+9≤h ∧ a≤2*h ∧ b≤2*h ∧ landing a (X m-2)=landing b (X k))

/-- The numerical parameters are q=18d+1, t0=16d, t1=12d and h=3s+2. -/
theorem descent (d s : ℕ) (dpos : 0<d) (even : d%2=0)
    (form : 2^(3*s+2)=54*d+4) (stop : Stopped (3*s+2) (18*d+1) (s+2))
    (prior : ∀ t, t<16*d → Psi t) : Good (27*d+1) ∧ Psi (16*d) := by
  have cutoff (n : ℕ) (pos : 0<n) (small : 128*n<18*d+1) : Good n := by
    apply bounded n n pos (by omega)
    intro b cost tag
    have eq : 12*(b/12)+7=b := by omega
    exact eq ▸ (CollatzOneOddClaims.phi_iff (b/12)).mpr (prior _ (by omega))
  have good : Good (X (s+2)-2) := by
    rcases stop with ⟨a,_,pos,small⟩|⟨k,a,b,kp,fit,_,_,hit⟩
    · exact (landing_good a _).mpr (cutoff _ pos small)
    · have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
      rw [pow_add (2:ℕ) (2*k) 9,form] at bound
      norm_num at bound
      have base := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤2*k by omega)
      have earlier : Good (mers (2*k)) := cutoff _ (by dsimp [mers]; omega)
        (by dsimp [mers]; omega)
      have normal := (landing_good (2*k+3) _).mp earlier
      rw [normal_arrival] at normal
      exact (same hit).mpr normal
  have e : landing (3*s+6) (27*(12*d)+17)=X (s+2)-2 := by
    rw [show 27*(12*d)+17=6*2^(3*s+2)-7 by omega]
    exact CollatzOneOddMersenne.smaller_antecedent s
  have ga : Good (27*(12*d)+17) := (landing_good (3*s+6) _).mpr (by rw [e]; exact good)
  have target := prior (12*d) (by omega) ga
  have pair : landing 3 (27*(12*d)+16)=landing 1 (27*d+1) := by
    simp only [landing,shortcut]; split_ifs <;> omega
  have gn := (same pair).mp target
  refine ⟨gn,?_⟩
  intro _
  have four : landing 4 (27*(16*d)+16)=27*d+1 := by
    simp only [landing,shortcut]; split_ifs <;> omega
  exact (landing_good 4 _).mpr (by rw [four]; exact gn)

end CollatzOneOddIndex
