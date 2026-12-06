import CollatzFinalExclude

namespace CollatzFinalRows
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzFinalSigned CollatzFinalLift CollatzFinalExclude
open CollatzPostRise CollatzTriplingCertificate CollatzCrest
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def Pass (c E a : ℕ) :=
  (List.range 18).all (fun i => CheckGap c E a (i+1))

theorem finite_ban (c E a : ℕ) (Emax : E≤36) (pass : Pass c E a=true)
    (d r : ℕ) (pos : 0<d) (fit : a≤r) :
    Banned d E (atS (den d) r (seed c d)) (evens (den d) r (seed c d)) := by
  by_cases small : d≤18
  · have inList : d-1∈List.range 18 := List.mem_range.mpr (by omega)
    have ok := List.all_eq_true.mp pass (d-1) inList
    rw [show d-1+1=d by omega] at ok
    exact banned_at c E a d r fit ok
  · constructor <;> intro _ <;> omega

structure Checked (c E a : ℕ) : Prop where
  target : Hit c 0 a E
  lower : Hit c 8 a (E-15)
  upper : Hit c 9 a (E-19)
  pass : Pass c E a=true

theorem row1 : Checked 6787109676 35 42 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem row2 : Checked 6033972566 36 45 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem first_clock (k c E a r w : ℕ) (kfit : 9≤k) (lo : 19≤E) (hi : E≤36)
    (room : E+1≤a) (fit : a≤r) (odd : w%2=1) (form : X k+c=2^r*w)
    (cert : Checked c E a) :
    let U := 3^(r-E-1)*w
    (landing r (X (k-8))=U-1 ∧ landing r (X k)=3*U-1 ∧ landing r (X (k-9))=9*U-1) ∧
    (BalancedAt k 8 (r+2) ∨ BalancedAt k 9 (r+2)) ∧
    (∀ d t, 0<d → d<k → t<r+2 → ¬BalancedAt k d t) := by
  intro U
  obtain ⟨pair,meet⟩ := bracket k c r w a E kfit fit room odd form cert.target cert.lower cert.upper lo
  refine ⟨pair,meet,?_⟩
  intro d t pd lt early
  exact none_before k c E a r w d t (by omega) fit (by omega) odd form cert.target
    (finite_ban _ _ _ hi cert.pass _ _ pd fit) (by omega)

theorem cutoff_X (H d : ℕ) (big : 3≤H) (dmin : 5≤d) (right : d<K H)
    (prior : Prior (Q H)) : Good (X (K H-d)) := by
  let j := K H-d
  have pos : 1≤j := by dsimp [j]; omega
  have eq : E H=2*K H := by dsimp [E,K]; omega
  have fit : 2*j+9≤E H := by dsimp [j]; omega
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) fit
  rw [pow_add] at pow
  have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤2*j by omega)
  have qf := (CollatzCrestCompanion.family_data H big).2.2.2.1
  change 3*Q H+1=2^(E H)*1 at qf
  have gm := below_least prior (show 0<mers (2*j) by dsimp [mers]; omega)
    (show 128*mers (2*j)<Q H by dsimp [mers]; norm_num at pow qf; omega)
  have v := (landing_good (2*j+3) _).mp gm
  rwa [normal_arrival] at v

theorem source_good (H d t : ℕ) (big : 3≤H) (dm : 5≤d) (sm : d<K H)
    (meet : BalancedAt (K H) d t) (prior : Prior (Q H)) : Good (X (K H)) :=
  (same meet.1).mpr (cutoff_X H d big dm sm prior)

theorem q_target (H : ℕ) (big : 3≤H) : Good (3*Q H) ↔ Good (X (K H)) := by
  have eq : E H=2*K H := by dsimp [E,K]; omega
  have qf := (CollatzCrestCompanion.family_data H big).2.2.2.1
  change 3*Q H+1=2^(E H)*1 at qf
  have ident : 3*Q H=mers (2*K H) := by dsimp [mers]; rw [←eq]; omega
  rw [ident,landing_good (2*K H+3) (mers (2*K H)),normal_arrival]

theorem license_target (H : ℕ) (big : 3≤H) : Good (3*(8*Q H-1)) ↔ Good (X (K H)) := by
  have f := CollatzCrestCompanion.family_data H big
  have tall := f.1
  have qf := f.2.2.2.1
  let a := 2^(E H-2)
  have pos : 0<a := by dsimp [a]; positivity
  have split : 2^(E H)=4*a := by
    conv_lhs => rw [show E H=2+(E H-2) by omega,pow_add]
    rfl
  have pred : 2^(E H-1)=2*a := by
    conv_lhs => rw [show E H-1=1+(E H-2) by omega,pow_add]
    rfl
  change 3*Q H+1=2^(E H)*1 at qf
  have cheap : 3*(8*Q H-1)=32*a-11 := by omega
  have arms (n : ℕ) (np : 0<n) : landing 5 (32*n-11)=landing 1 (2*n-1) := by
    simp only [landing,shortcut]; split_ifs <;> omega
  have left : landing 5 (3*(8*Q H-1))=landing 1 (mers (E H-1)) := by rw [cheap,mers,pred];exact arms _ pos
  obtain ⟨l,r⟩ := adjacent_even (E H) (by omega) (by dsimp [E];omega)
  have mer : mers (E H)=3*Q H := by dsimp [mers];omega
  exact (same left).trans ((same (l.trans r.symm)).trans (mer.symm ▸ q_target H big))

end CollatzFinalRows
