import CollatzQuadraticRun

/-! Strictly licensed sources for the close Mersenne gaps. The same `Prior`
as in the original 432-row cutoff is used throughout. -/
namespace CollatzMersenneCloseSource
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzFinalSigned
open CollatzTriplingCertificate CollatzNormalizedCatalogue CollatzLatePowers
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

def m (H : ℕ) := E H-4
def a (H : ℕ) := mers (m H)/3
def b (H : ℕ) := (2*a H-1)/3

theorem index (H : ℕ) : E H=2*K H := by dsimp [E,K];omega

theorem odd_arrival (j : ℕ) (positive : 0<j) :
    landing (2*j+2) (mers (2*j-1))=X j := by
  obtain ⟨l,r⟩ := adjacent_even (2*j) (by omega) (by omega)
  have step := congrArg (landing 1) (l.trans r.symm)
  have lo := (clocks (2*j+1) 1 (mers (2*j-1))).1
  have hi := (clocks (2*j+2) 1 (mers (2*j))).1
  exact lo.trans (step.trans (hi.symm.trans (normal_arrival j)))

private theorem binary (k : ℕ) : Good (2^k) := by
  induction k with
  | zero => simpa using good_one
  | succ k ih => rw [pow_succ,Nat.mul_comm]; exact (even_step _).mpr ih

/-- Both arms, the exact residues, the original bound, and the antecedent
before any application of the tripling prior. -/
theorem source (H : ℕ) (large : 2≤H) :
    m H%18=16 ∧ a H%9=2 ∧ b H%12=7 ∧ 0<b H ∧ b H<Q H ∧
    shortcut (b H)=a H ∧ shortcut (a H)=2^(m H-1) ∧ Good (b H) ∧
    landing 2 (3*b H)=mers (m H-1) ∧ landing (E H) (3*b H)=X (K H-2) := by
  let z := 3^(H-2)-1
  have p : 0<3^(H-2) := by positivity
  have exp : 3^H=9*3^(H-2) := by nth_rw 1 [show H=2+(H-2) by omega];rw [pow_add];rfl
  have mm : m H=18*z+16 := by dsimp [m,E,z];rw [exp];omega
  have ee : E H=m H+4 := by dsimp [m,E];rw [exp];omega
  have md := (((by decide : 2^18 ≡ 1 [MOD 27]).pow z).mul_right (2^16))
  have res : 2^(m H)%27=7 := by
    rw [mm,pow_add,pow_mul]
    simpa only [Nat.ModEq,one_pow,one_mul,show (2:ℕ)^16%27=7 by decide] using md
  have split : 2^(m H)=2*2^(m H-1) := by
    conv_lhs => rw [show m H=(m H-1)+1 by omega,pow_succ]
    exact Nat.mul_comm _ _
  have sa : 3*a H+1=2^(m H) := by dsimp [a,mers];omega
  have ar : a H%9=2 := by omega
  have br : b H%12=7 := by dsimp [b];omega
  have sb : 3*b H+1=2*a H := by dsimp [b];omega
  have powhi : 2^(E H)=16*2^(m H) := by rw [ee,pow_add];ring
  have size : b H<Q H := by dsimp [Q,mers];rw [powhi];omega
  have low1 : shortcut (b H)=a H := by rw [shortcut,if_neg (by omega),sb];omega
  have low2 : shortcut (a H)=2^(m H-1) := by rw [shortcut,if_neg (by omega),sa,split];omega
  have lower : landing 2 (b H)=2^(m H-1) := by change shortcut (shortcut (b H))=_;rw [low1,low2]
  have gb := (landing_good 2 (b H)).mpr (lower.symm ▸ binary (m H-1))
  have first : shortcut (3*b H)=2*mers (m H-1) := by
    rw [shortcut,if_neg (by omega)];dsimp [mers];omega
  have upper : landing 2 (3*b H)=mers (m H-1) := by change shortcut (shortcut (3*b H))=_;rw [first];simp [shortcut]
  have ix := index H
  have par : m H=2*(K H-2) := by omega
  have norm := (clocks 2 (m H+2) (3*b H)).1
  rw [upper,show 2+(m H+2)=E H by omega] at norm
  have land : landing (m H+2) (mers (m H-1))=X (K H-2) := by
    rw [par]; exact odd_arrival (K H-2) (by omega)
  exact ⟨by omega,ar,br,by omega,size,low1,low2,gb,upper,norm.trans land⟩

theorem licensed (H : ℕ) (large : 2≤H) (prior : Prior (Q H)) :
    Good (3*b H) ∧ Good (X (K H-2)) := by
  obtain ⟨_,_,tag,_,size,_,_,gb,_,land⟩ := source H large
  have g := prior _ size (by omega) gb
  exact ⟨g,land ▸ (landing_good (E H) (3*b H)).mp g⟩

private theorem down_one {q j : ℕ} (prior : Prior q) (pos : 0<j)
    (size : mers (2*j+1)<q) (root : Good (mers (2*(j+1)))) : Good (mers (2*j)) := by
  let u := 4^(j-1)
  have up : 0<u := by dsimp [u];positivity
  have um := (by decide : (4:ℕ)≡1 [MOD 3]).pow (j-1)
  have mod : u%3=1 := by simpa [Nat.ModEq,u] using um
  have x : 2^(2*j)=4*u := by
    dsimp [u];rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add];congr 1;omega
  have hi : mers (2*j+1)=8*u-1 := by dsimp [mers];rw [pow_succ,x];omega
  have lo : mers (2*j)=4*u-1 := by dsimp [mers];rw [x]
  have pair := adjacent_even (2*(j+1)) (by omega) (by omega)
  rw [show 2*(j+1)-1=2*j+1 by omega] at pair
  have prev : Good (mers (2*j+1)) := any_meeting root (pair.1.trans pair.2.symm)
  have tag : mers (2*j+1)%6=1 := by rw [hi];omega
  have triple := prior _ size tag prev
  have meet := (triple_switch u up).2.trans (triple_switch u up).1.symm
  rw [←hi,←lo] at meet
  exact any_meeting triple meet

/-- The rank decreases from J to j, licensing each odd predecessor only
after its ordinary meeting with the already rooted even Mersenne. -/
theorem all_below {q J : ℕ} (prior : Prior q) (root : Good (mers (2*J)))
    (size : mers (2*J)<q) (j : ℕ) (pos : 0<j) (fit : j≤J) : Good (mers (2*j)) := by
  have walk (d : ℕ) : d<J → Good (mers (2*(J-d))) := by
    induction d with
    | zero => simpa using fun (_ : 0<J) => root
    | succ d ih =>
      intro sm
      let i := J-(d+1)
      have ip : 0 < i := by dsimp [i];omega
      have ix : J-d=i+1 := by dsimp [i];omega
      have prev := ih (by omega)
      rw [ix] at prev
      have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2*i+1≤2*J by dsimp [i];omega)
      have ibound : mers (2*i+1)<q := (Nat.sub_le_sub_right le 1).trans_lt size
      exact down_one (j:=i) prior ip ibound prev
  have g := walk (J-j) (by omega)
  rwa [show J-(J-j)=j by omega] at g

theorem earlier (H j : ℕ) (large : 2≤H) (prior : Prior (Q H)) (pos : 0<j)
    (fit : j≤K H-2) : Good (X j) := by
  have gx := (licensed H large prior).2
  have root : Good (mers (2*(K H-2))) := (landing_good _ _).mpr ((normal_arrival (K H-2)).symm ▸ gx)
  have ix := index H
  have p := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) large
  have bound : 2≤K H := by dsimp [K];norm_num at p;omega
  have eq : 2^(E H)=16*2^(2*(K H-2)) := by
    rw [show E H=4+2*(K H-2) by omega,pow_add];rfl
  have powpos : 0<2^(2*(K H-2)) := by positivity
  have small : mers (2*(K H-2))<Q H := by dsimp [Q,mers];rw [eq];omega
  have gm := all_below prior root small j pos fit
  exact normal_arrival j ▸ (landing_good _ _).mp gm

#print axioms source
#print axioms earlier
end CollatzMersenneCloseSource
