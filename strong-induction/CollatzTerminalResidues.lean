import CollatzStrongInduction
import Mathlib.Tactic.IntervalCases

/-!
# Residue classes at the first lower hit

For z congruent to 2 modulo 3, call T^m(9z+2) a first-hit terminal if
m is the first time T^m(z)=1. The declarations below prove that first-hit
terminals attain every binary residue, even with lower input 5 * 256^j.

Here is a proof of the general integer-modulus statement. Write the modulus
as 2^a N, with N=3^g d odd and d coprime to 6. The sole exclusion is a
multiple of 3 when g>0. Indeed Y starts at 2 modulo 3, and both possible
steps preserve being a unit modulo 3.

On residues modulo N, let E(x)=x/2 and O(x)=(3x+1)/2. From any admissible
residue one can reach -1 and from -1 one can reach any admissible target.
Modulo d, E and O are permutations. The group they generate contains
(O E)(E O)^{-1}, translation by 1/4. Thus it acts transitively, and every
inverse is also a positive word since the permutations have finite orders.
First bring a residue to -1 modulo d and apply O exactly g times. The result
is -1 modulo N since O^g(x)+1=(3/2)^g(x+1). To go outward to r, select b
with -2^{-b}=r modulo 3^g, omitting this condition for g=0. This is
possible since 2 generates the units: v_3(4^(3^i)-1)=i+1 by cubing.
Before the final word O^g followed by E^b, steer the d-coordinate to the
unique required preimage. Shortest paths into and out of -1 each have length
less than or equal to N-1. At -1 the branch O supplies a one-step loop.
Thus any sufficiently long exact word length, in particular every L>=2N,
can be used.

Take P=ord_d(9), or P=1 when d=1, and h=3+v_2(P). Choose m=4 modulo 6
with m>=h+2N. Set w=(2^m-1)/3, j=P(n+g+1), z=16^j w. Then z=2 modulo 3
and its first hit time is 4j+m: it halves to w, takes its only odd step
and halves to 1. At time 4j its partner is B_n=9^(j+1) w+2 by the two-step
identity T^2(4u+2)=3u+2. The B_n agree modulo N and modulo 2^h. For s>t,
v_2(B_s-B_t)=h+v_2(s-t), since v_2(9^k-1)=3+v_2(k).
The first h parity bits are fixed, so U_n=T^h(B_n) are equal modulo N
and satisfy v_2(U_s-U_t)=v_2(s-t): differences are multiplied by
3^q/2^h, where q is the common odd count. In particular U_n runs through
all residues modulo 2^b on each complete index period of length 2^b.

Choose a word of length m-h taking the common residue of U_n to the
requested residue modulo N. For this word and a requested final residue
modulo 2^a, exactly one starting residue modulo 2^(a+m-h) works. Read the
word backwards using x=2y or x=3^{-1}(2y-1), adding one binary digit per
step. Infinitely many n have precisely that U_n residue. The ordinary
positive trajectories execute the word and their first-hit terminals satisfy
both required congruences. Their terminal sizes tend to infinity, since
B_n tends to infinity and the subsequent m-step trajectory is at least
B_n/2^m. This establishes realizability for all admissible congruences.
The general integer-modulus proof in this comment is a mathematical proof;
the declarations below check the binary family and its fixed-input bound.
-/

namespace CollatzTerminalResidues
open CollatzStrongInduction

def lower (j : ℕ) := 2^(8*j)*5
def terminal (j : ℕ) := (3645*81^j+227)/16
def FirstHit (m z : ℕ) := landing m z=1 ∧ ∀ i<m, landing i z≠1

private theorem compose (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut x)

private theorem halves (t v : ℕ) : landing t (2^t*v)=v := by
  induction t generalizing v with
  | zero => simp [landing]
  | succ t ih =>
    rw [pow_succ,show 2^t*2*v=2*(2^t*v) by ring,landing]
    simpa [shortcut] using ih v

private theorem pad (t a : ℕ) : landing (2*t) (4^t*a+2)=3^t*a+2 := by
  induction t generalizing a with
  | zero => simp [landing]
  | succ t ih =>
    have pair (v : ℕ) : landing 2 (4*v+2)=3*v+2 := by
      simp only [landing,shortcut]; split_ifs <;> omega
    rw [show 2*(t+1)=2+2*t by omega,compose,pow_succ,
      show 4^t*4*a+2=4*(4^t*a)+2 by ring,pair,
      show 3*(4^t*a)+2=4^t*(3*a)+2 by ring,ih,pow_succ]; ring

private theorem mod16 (j : ℕ) : 81^j % 16=1 := by
  have h : 81^j ≡ 1^j [MOD 16] := (by decide : 81 ≡ 1 [MOD 16]).pow j
  simpa [Nat.ModEq] using h

theorem scaled (j : ℕ) : 16*terminal j=3645*81^j+227 := by
  have := mod16 j
  unfold terminal
  omega

theorem first_hit (j : ℕ) : FirstHit (8*j+4) (lower j) := by
  have base : landing (8*j) (lower j)=5 := halves (8*j) 5
  refine ⟨by rw [compose,base]; decide,?_⟩
  intro i h
  by_cases hi : i<8*j
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show i≤8*j by omega)
    unfold lower
    rw [hs,pow_add,Nat.mul_assoc,halves]
    have : 0<2^s := by positivity
    omega
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 8*j ≤ i by omega)
    have small : s<4 := by omega
    rw [hs,compose,base]
    interval_cases s <;> decide

theorem terminal_formula (j : ℕ) :
    landing (8*j+4) (9*lower j+2)=terminal j := by
  have lo : 2^(8*j)=4^(4*j) := by
    rw [show 8*j=2*(4*j) by omega,pow_mul]; rfl
  have normal : 9*lower j+2=4^(4*j)*45+2 := by unfold lower; rw [lo]; ring
  rw [normal,compose,show 8*j=2*(4*j) by omega,pad,pow_mul]
  change landing 4 (81^j*45+2)=terminal j
  let v := (81^j*45+2)/16
  have repr : 81^j*45+2=15+2^4*v := by
    have := mod16 j
    dsimp [v]; omega
  rw [repr,landing_cylinder]
  have e : landing 4 15=80 := by decide
  have q : oddCount 4 15=4 := by decide
  have ht := scaled j
  rw [e,q]
  norm_num at repr ⊢
  omega

theorem lower_residue (j : ℕ) : lower j % 3=2 := by
  have h : 2^(8*j) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (by decide : 2^8 ≡ 1 [MOD 3]).pow j
  have := h.mul_right 5
  simpa [lower,Nat.ModEq] using this

private theorem power_bit (h : ℕ) : ∃ u, Odd u ∧ 81^(2^h)=1+16*2^h*u := by
  induction h with
  | zero => exact ⟨5,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨u,hu,e⟩ := ih
    obtain ⟨v,hv⟩ := hu
    refine ⟨u+8*2^h*u^2,⟨v+4*2^h*u^2,by nlinarith only [hv]⟩,?_⟩
    rw [pow_succ 2 h,pow_mul 81 (2^h) 2,e]; ring

theorem terminal_toggle (j h : ℕ) :
    ∃ u, Odd u ∧ terminal (j+2^h)=terminal j+2^h*u := by
  obtain ⟨v,hv,hp⟩ := power_bit h
  refine ⟨3645*81^j*v,((by decide : Odd (3645:ℕ)).mul ((by decide : Odd (81:ℕ)).pow)).mul hv,?_⟩
  have e := scaled (j+2^h)
  rw [pow_add,hp] at e
  nlinarith only [e,scaled j]

private theorem toggle {x r m u : ℕ} (hu : Odd u) (known : x ≡ r [MOD m]) :
    x ≡ r [MOD 2*m] ∨ x+m*u ≡ r [MOD 2*m] := by
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp known
  by_cases e : v%2=0
  · left; apply Nat.modEq_iff_dvd.mpr; refine ⟨v/2,?_⟩
    push_cast
    have eq : v=2*(v/2) := by omega
    nlinarith only [hv,congrArg (fun z : ℤ => (m:ℤ)*z) eq]
  · right; apply Nat.modEq_iff_dvd.mpr; refine ⟨(v-u)/2,?_⟩
    push_cast
    have odd : (u:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hu
    have eq : v-(u:ℤ)=2*((v-u)/2) := by omega
    nlinarith only [hv,congrArg (fun z : ℤ => (m:ℤ)*z) eq]

theorem first_hit_residue (h r B : ℕ) :
    ∃ j≥B, lower j%3=2 ∧ FirstHit (8*j+4) (lower j) ∧
      landing (8*j+4) (9*lower j+2) ≡ r [MOD 2^h] := by
  have lift (n : ℕ) : ∃ j≥B, terminal j ≡ r [MOD 2^n] := by
    induction n with
    | zero => exact ⟨B,le_rfl,by simp only [pow_zero,Nat.ModEq,Nat.mod_one]⟩
    | succ n ih =>
      obtain ⟨j,hj,e⟩ := ih
      obtain ⟨u,hu,shift⟩ := terminal_toggle j n
      rw [pow_succ,Nat.mul_comm (2^n)]
      rcases toggle hu e with s|s
      · exact ⟨j,hj,s⟩
      · exact ⟨j+2^n,hj.trans (Nat.le_add_right _ _),shift ▸ s⟩
  obtain ⟨j,hj,e⟩ := lift h
  exact ⟨j,hj,lower_residue j,first_hit j,by rwa [terminal_formula]⟩

/-- At these actual residues the larger terminal meets the terminal witnessed
one lower step earlier. The two affine slopes differ by exactly 3^3. -/
theorem adjacent_depth_meeting (x : ℕ) (hx : x%16384=9944 ∨ x%16384=10416) :
    landing 14 (27*x+26)=landing 14 x := by
  have lift (r p : ℕ) (res : x%16384=r)
      (meet : landing 14 (27*r+26)=landing 14 r)
      (lo : oddCount 14 r=p+3) (hi : oddCount 14 (27*r+26)=p) :
      landing 14 (27*x+26)=landing 14 x := by
    let n := x/16384
    have rep : x=r+2^14*n := by dsimp [n]; omega
    have rep' : 27*x+26=(27*r+26)+2^14*(27*n) := by rw [rep]; ring
    rw [rep',landing_cylinder,hi,meet,rep,landing_cylinder,lo,pow_add]; ring
  rcases hx with h|h
  · exact lift 9944 3 h (by decide) (by decide) (by decide)
  · exact lift 10416 2 h (by decide) (by decide) (by decide)

theorem terminal_depth_transfer (x : ℕ) (hx : x%16384=9944 ∨ x%16384=10416) :
    Good x → Good (27*x+26) := by
  intro h
  apply (landing_good 14 _).mpr
  rw [adjacent_depth_meeting x hx]
  exact (landing_good 14 x).mp h

set_option exponentiation.threshold 8192 in
/-- For j>=1 and a=6j+2 the lower starts 2(2^a-1)/3 and (2^(a+2)-1)/3 first
hit 1 one step apart. Their respective terminals are 3^a-1 and 3^(a+3)-1. -/
theorem one_step_earlier (j : ℕ) (hj : j%2048=214 ∨ j%2048=1023) :
    Good (3^(6*j+2)-1) → Good (3^(6*j+5)-1) := by
  have base : 3^(6*j+2)=9*729^j := by rw [pow_add,pow_mul]; ring
  have periodic (r n : ℕ) : 729^(r+2048*n) ≡ 729^r [MOD 16384] := by
    rw [pow_add,pow_mul]
    simpa using ((by decide : 729^2048 ≡ 1 [MOD 16384]).pow n).mul_left (729^r)
  have value (r c : ℕ) (hr : j%2048=r) (calcMod : (9*729^r)%16384=c+1) :
      (3^(6*j+2)-1)%16384=c := by
    have repr : r+2048*(j/2048)=j := by omega
    have eq := (periodic r (j/2048)).mul_left 9
    rw [repr] at eq
    have hh : (9*729^j)%16384=(9*729^r)%16384 := eq
    rw [base]; omega
  have target : 3^(6*j+5)-1=27*(3^(6*j+2)-1)+26 := by
    rw [show 6*j+5=(6*j+2)+3 by omega,pow_add]
    have pos : 0<3^(6*j+2) := by positivity
    norm_num; omega
  rw [target]
  apply terminal_depth_transfer
  rcases hj with h|h
  · exact Or.inl (value 214 9944 h (by decide))
  · exact Or.inr (value 1023 10416 h (by decide))

end CollatzTerminalResidues
