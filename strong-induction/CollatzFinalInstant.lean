import CollatzFinalParent

namespace CollatzFinalInstant
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue CollatzPostRise
open CollatzTriplingCertificate CollatzFinalSigned CollatzFinalLift CollatzFinalRows CollatzFinalParent
set_option autoImplicit false
set_option maxHeartbeats 1800000

def D (d : ℕ) : ℤ := 3*den d
def num (d : ℕ) : ℤ := -3*(X d:ℤ)-4
def Instant (ell d : ℕ) :=
  atS (D d) (ell+5) (num d)=D d ∧ count (D d) (ell+5) (num d)=2*d+2
instance (ell d : ℕ) : Decidable (Instant ell d) := by unfold Instant;infer_instance

theorem source_lift (H ell z d : ℕ) (tag : H%32=25) (fit : d≤K H) (odd : z%2=1)
    (form : 3*w H-1=2^ell*z) :
    D d*(landing (ell+5) (X (K H-d)):ℤ)=atS (D d) (ell+5) (num d)+
      3^(count (D d) (ell+5) (num d))*(z:ℤ) ∧
    oddCount (ell+5) (X (K H-d))=count (D d) (ell+5) (num d) := by
  obtain ⟨shape,wt,_,_,_⟩ := five H tag
  have tr := translate (K H-d) d
  rw [Nat.sub_add_cancel fit] at tr
  have value : 3*X (K H)+4=2^(ell+5)*z := by
    rw [show 2^(ell+5)*z=32*(2^ell*z) by rw [pow_add];ring,←form];omega
  rw [tr] at value
  have valueZ := congrArg (fun n : ℕ => (n:ℤ)) value
  push_cast at valueZ
  have par : D d%2=1 := by rw [D,Int.mul_emod,den_odd];decide
  apply lift _ _ _ _ _ par
  dsimp [D,den,num]
  nlinarith only [valueZ]

theorem stop (H ell z d : ℕ) (tag : H%32=25) (fit : d<K H) (odd : z%2=1)
    (form : 3*w H-1=2^ell*z) (cert : Instant ell d) :
    landing (ell+5) (X (K H-d))=3*z+1 ∧
    landing 1 z=landing (ell+6) (X (K H-d)) ∧ BalancedAt (K H) d (ell+6) := by
  obtain ⟨s,p⟩ := source_lift H ell z d tag (by omega) odd form
  rw [cert.1,cert.2,show (3:ℤ)^(2*d+2)=D d*3 by rw [D,den_pow,pow_add];ring] at s
  have eq : D d*(landing (ell+5) (X (K H-d)):ℤ)=D d*(3*(z:ℤ)+1) := by rw [s];ring
  have nonzero : D d≠0 := by dsimp [D,den];positivity
  have hit : landing (ell+5) (X (K H-d))=3*z+1 := by exact_mod_cast mul_left_cancel₀ nonzero eq
  obtain ⟨_,_,target,_,p0⟩ := exit H ell z tag odd form
  rw [Nat.add_comm 5 ell] at target p0
  obtain ⟨t0,g0⟩ := clocks (ell+5) 1 (X (K H))
  obtain ⟨t1,g1⟩ := clocks (ell+5) 1 (X (K H-d))
  rw [target] at t0; rw [hit] at t1
  have eq1 : landing 1 z=landing 1 (3*z+1) := by
    change shortcut z=shortcut (3*z+1)
    rw [shortcut,if_neg (by omega),shortcut,if_pos (by omega)]
  have bal : 2*d+oddCount (ell+6) (X (K H))=oddCount (ell+6) (X (K H-d)) := by
    rw [target,p0] at g0;rw [hit,p,cert.2] at g1
    rw [show oddCount 1 z=1 by change z%2+0=1; omega] at g0
    rw [show oddCount 1 (3*z+1)=0 by change (3*z+1)%2+0=0; omega] at g1
    change oddCount (ell+6) (X (K H))=1+1 at g0
    change oddCount (ell+6) (X (K H-d))=2*d+2+0 at g1
    omega
  exact ⟨hit,eq1.trans t1.symm,t0.trans (eq1.trans t1.symm),bal⟩

theorem conclusion (H ell z d : ℕ) (tag : H%32=25) (fit : d<K H) (low : 5≤d)
    (odd : z%2=1) (form : 3*w H-1=2^ell*z) (cert : Instant ell d)
    (prior : Prior (Q H)) : Good (3*Q H) ∧ CollatzCrest.Phi (8*Q H-1) := by
  have sz := Nat.mod_le H 32
  rw [tag] at sz
  have g := source_good H d _ (by omega) low fit (stop H ell z d tag fit odd form cert).2.2 prior
  exact ⟨(q_target H (by omega)).mpr g,fun _ => (license_target H (by omega)).mpr g⟩

theorem at31 : Instant 31 7 := by decide +kernel
theorem at45 : Instant 45 9 := by decide +kernel
theorem at67 : Instant 67 17 := by decide +kernel
theorem at83 : Instant 83 22 := by decide +kernel

end CollatzFinalInstant
