import CollatzOneOddWords

/-! The restricted cofactor theorem and its separate consequence for the old rank. -/
namespace CollatzOneOddClaims
open CollatzStrongInduction CollatzCrest CollatzOneOddWords
set_option autoImplicit false
set_option maxHeartbeats 2500000

def Psi (t : ℕ) := Good (27*t+17) → Good (27*t+16)

theorem phi_iff (t : ℕ) : Phi (12*t+7) ↔ Psi t := by
  obtain ⟨a,b⟩ := CollatzCrestDescent.neighbor_states t
  rw [Phi,Psi,landing_good 2 (12*t+7),landing_good 2 (3*(12*t+7)),a,b]

theorem bounded (full : Covers 2 1) (N n : ℕ) (pos : 0<n) (le : n≤N)
    (prior : ∀ b, b≤128*N → b%12=7 → Phi b) : Good n :=
  sound (rooted full n (128*N) (4096*N) pos (by omega) (by omega)) prior

theorem all_iff (full : Covers 2 1) : (∀ n, 0<n → Good n) ↔ ∀ t, Psi t := by
  constructor
  · intro all t _; exact all _ (by omega)
  · intro laws n pos
    apply bounded full n n pos (Nat.le_refl n)
    intro b _ tag
    have eq : b=12*(b/12)+7 := by omega
    exact eq.symm ▸ (phi_iff (b/12)).mpr (laws (b/12))

private theorem rank16 (c : ℕ) (fit : 16≤height c) :
    3^16*(3*c+1)≤2^16*rho c := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le fit
  rw [(parts c).2,rho,eq,pow_add,pow_add]
  have le := Nat.mul_le_mul_left (3^16*2^16*core c)
    (Nat.pow_le_pow_left (by decide : 2≤3) j)
  nlinarith only [le]

theorem least_failure (full : Covers 2 1) (q : ℕ) (eligible : Eligible q) (bad : ¬Phi q)
    (prior : ∀ b, Eligible b → rho b<rho q → Phi b) : height q≤15 := by
  by_contra! large
  have qpos : 0<q := by change q%6=1 at eligible; omega
  apply bad
  intro _
  apply bounded full (3*q) (3*q) (by omega) (by omega)
  intro b fee tag
  obtain ⟨el,_,eq⟩ := one_rank b tag
  apply prior b el
  have rank := rank16 q (by omega)
  norm_num at rank
  omega

end CollatzOneOddClaims
