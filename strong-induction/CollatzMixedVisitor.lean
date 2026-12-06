import CollatzRiseVisitorBlocks

/-! Bidirectional suffix lift, all-word projection, and the rooted H=2 example. -/
namespace CollatzMixedVisitor
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzCrest
open CollatzTriplingCertificate CollatzRunVisitors
set_option autoImplicit false
set_option maxHeartbeats 2800000

def D (H : ℕ) := 3^(H+1)*U H
def Y (H : ℕ) := shortcut (3*Q H)

theorem shape (H : ℕ) (pos : 0<H) :
    2^(E H-2)=D H+1 ∧ 3*Q H=4*D H+3 ∧ Q H%6=1 ∧ Y H=5+2*(3^(H+2)*U H) := by
  obtain ⟨u,_,_,q⟩ := unit_spec H pos
  have d : D H=3*(3^H*U H) := by dsimp [D];rw [pow_succ];ring
  have z : 3*Q H=4*D H+3 := by rw [q,d];ring
  have e : 3^H=3*3^(H-1) := by
    conv_lhs => rw [show H=1+(H-1) by omega,pow_add]
    rfl
  have tag : Q H%6=1 := by rw [q,e];ring_nf;omega
  have more : 3^(H+2)*U H=3*D H := by rw [show H+2=(H+1)+1 by omega,pow_succ];dsimp [D];ring
  refine ⟨by dsimp [D];omega,z,tag,?_⟩
  rw [Y,shortcut,if_neg (by omega),more,z];omega

/-- Split off exactly k odd departures, taking zero time for k=0 if desired. -/
theorem cut (n x k : ℕ) (fit : k≤oddCount n x) : ∃ r≤n, oddCount r x=k := by
  induction n generalizing x k with
  | zero => exact ⟨0,by omega,by simp only [oddCount] at fit ⊢;omega⟩
  | succ n ih =>
    by_cases zero : k=0
    · exact ⟨0,by omega,zero.symm⟩
    · rw [oddCount] at fit
      obtain ⟨r,rr,rv⟩ := ih (shortcut x) (k-x%2) (by omega)
      exact ⟨r+1,by omega,by rw [oddCount,rv];omega⟩

private theorem tube (t x z : ℕ) (bound : x≤2^t*z) : landing t x≤3^(oddCount t x)*z := by
  induction t generalizing x z with
  | zero => simpa [landing,oddCount] using bound
  | succ t ih =>
    rw [show 2^(t+1)*z=2*(2^t*z) by rw [pow_succ];ring] at bound
    by_cases even : x%2=0
    · have near : shortcut x≤2^t*z := by rw [shortcut,if_pos even];omega
      simpa [landing,oddCount,even] using ih (shortcut x) z near
    · have odd : x%2=1 := by omega
      have near : shortcut x≤2^t*(3*z) := by
        rw [shortcut,if_neg even]
        nlinarith only [show x+1≤2*(2^t*z) by omega,show 2*((3*x+1)/2)=3*x+1 by omega]
      have out := ih (shortcut x) (3*z) near
      rw [landing,oddCount,odd,pow_add];nlinarith only [out]

theorem project (t x v c p : ℕ) (cp : 0<c) (cnt : oddCount t x=p)
    (hit : landing t x=3^p*v+c) :
    ∃ g, 0<g ∧ x=g+2^t*v ∧ landing t g=c ∧ oddCount t g=p := by
  have need : 2^t*v<x := by
    by_contra! neg
    have h := tube t x v neg
    rw [cnt,hit] at h;omega
  let g := x-2^t*v
  have form : x=g+2^t*v := by dsimp [g];omega
  have ct := CollatzPowers.count_cylinder t g v
  rw [←form,cnt] at ct
  have land := landing_cylinder t g v
  rw [←form,hit,←ct] at land
  exact ⟨g,by dsimp [g];omega,form,by omega,ct.symm⟩

theorem suffix_iff (H t x : ℕ) (hp : 0<H) :
    (landing t x=Y H ∧ oddCount t x=H+2) ↔
      ∃ c, 0<c ∧ x=c+2^(t+1)*U H ∧ landing t c=5 ∧ oddCount t c=H+2 := by
  have tr : 2^(t+1)*U H=2^t*(2*U H) := by rw [pow_succ];ring
  have y : Y H=3^(H+2)*(2*U H)+5 := by rw [(shape H hp).2.2.2];ring
  constructor
  · rintro ⟨land,cnt⟩
    rw [y] at land
    simpa only [tr] using project t x (2*U H) 5 (H+2) (by decide) cnt land
  · rintro ⟨c,_,form,land,cnt⟩
    rw [tr] at form
    rw [form,landing_cylinder,CollatzPowers.count_cylinder,land,cnt,y,Nat.add_comm 5];exact ⟨rfl,rfl⟩

theorem visitor_suffix (H b s : ℕ) (big : 3≤H) (tag : Eligible b) (proper : b<Q H)
    (hit : landing s (3*b)=Y H) : ∃ r t c, r+t=s ∧ 0<c ∧
      landing r (3*b)=c+2^(t+1)*U H ∧ landing t c=5 ∧ oddCount t c=H+2 := by
  have facts := shape H (by omega)
  have fm : mers (E H)=3*Q H := by
    have p : 2^(E H)=4*2^(E H-2) := by
      conv_lhs => rw [show E H=2+(E H-2) by dsimp [E];omega,pow_add]
      rfl
    rw [mers,p,facts.1,facts.2.1];omega
  have rise : landing 1 (mers (E H))=Y H := by rw [fm];rfl
  have enough := CollatzRiseVisitorBlocks.surplus H 1 s b big tag proper
    (Or.inl ⟨by dsimp [E];omega,hit.trans rise.symm⟩)
  obtain ⟨r,le,cnt⟩ := cut s (3*b) (oddCount s (3*b)-(H+2)) (by omega)
  have parts := clocks r (s-r) (3*b)
  rw [show r+(s-r)=s by omega] at parts
  obtain ⟨c,cp,form,land,od⟩ := (suffix_iff H (s-r) (landing r (3*b)) (by omega)).mp
    ⟨parts.1.symm.trans hit,by omega⟩
  exact ⟨r,s-r,c,by omega,cp,form,land,od⟩

theorem rooted_control (prior : Prior 349525) : Good 153253 ∧ Good (3*153253) ∧
    landing 15 (3*153253)=7+2^8*9709 ∧ landing 7 7=5 ∧ oddCount 7 7=4 ∧
    landing 22 (3*153253)=shortcut (3*349525) ∧ Good (3*349525) := by
  have lower : landing 41 153253=2188 := by decide +kernel
  have gb := (landing_good 41 153253).mpr (lower.symm ▸ below_least prior (by decide) (by decide : 128*2188<349525))
  have upper := prior 153253 (by decide) (by decide) gb
  have hit : landing 22 (3*153253)=landing 1 (3*349525) := by decide +kernel
  exact ⟨gb,upper,by decide +kernel,by decide,by decide,hit,CollatzLatePowers.any_meeting upper hit.symm⟩

theorem odd_predecessor (z : ℕ) (_pos : 0<z) (odd : z%2=1) (unit : z%3≠0) :
    ∃ j y, 1≤j ∧ j≤4 ∧ 0<y ∧ y%2=1 ∧ y%3≠0 ∧ 3*y+1=2^j*z ∧
      landing j y=z ∧ oddCount j y=1 := by
  have pick : ∃ j, 1≤j ∧ j≤4 ∧ ((2^j*z)%9=4 ∨ (2^j*z)%9=7) := by
    rcases (show z%9=1 ∨ z%9=2 ∨ z%9=4 ∨ z%9=5 ∨ z%9=7 ∨ z%9=8 by omega) with h|h|h|h|h|h
    · exact ⟨2,by decide,by decide,by norm_num;omega⟩
    · exact ⟨1,by decide,by decide,by norm_num;omega⟩
    · exact ⟨2,by decide,by decide,by norm_num;omega⟩
    · exact ⟨3,by decide,by decide,by norm_num;omega⟩
    · exact ⟨4,by decide,by decide,by norm_num;omega⟩
    · exact ⟨1,by decide,by decide,by norm_num;omega⟩
  obtain ⟨j,low,hi,mod⟩ := pick
  let y := (2^j*z-1)/3
  have even : 2^j*z=2*(2^(j-1)*z) := by
    conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ]
    ring
  have eq : 3*y+1=2^j*z := by dsimp [y];omega
  have yo : y%2=1 := by omega
  have first : shortcut y=2^(j-1)*z := by rw [shortcut,if_neg (by omega),eq,even];omega
  obtain ⟨v,p⟩ := CollatzRunVisitors.halves (j-1) z
  have split := clocks 1 (j-1) y
  rw [show 1+(j-1)=j by omega,show landing 1 y=2^(j-1)*z from first,
    show oddCount 1 y=1 by change y%2+0=1;omega,v,p] at split
  exact ⟨j,y,low,hi,by omega,yo,by omega,eq,split.1,by omega⟩

#print axioms visitor_suffix
#print axioms rooted_control
#print axioms odd_predecessor
end CollatzMixedVisitor
