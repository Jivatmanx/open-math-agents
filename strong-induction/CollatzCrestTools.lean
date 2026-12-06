import CollatzRiseRoutes

/-! Deterministic finite arms for tripling. The magnitude map represents
the shortcut on a nonpositive signed seed; every convergence assertion
below uses the positive-integer map. -/
namespace CollatzCrest
open CollatzStrongInduction CollatzRiseRoutes
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Phi (q : ℕ) := Good q → Good (3*q)
def Eligible (q : ℕ) := q%6=1

private theorem decomposition (q : ℕ) :
    ∃ h u : ℕ, Odd u ∧ 3*q+1=2^h*u := Nat.exists_eq_two_pow_mul_odd (by omega)

noncomputable def height (q : ℕ) := (decomposition q).choose
noncomputable def core (q : ℕ) := (decomposition q).choose_spec.choose
noncomputable def rho (q : ℕ) := 3^(height q)*core q

theorem parts (q : ℕ) : Odd (core q) ∧ 3*q+1=2^(height q)*core q :=
  (decomposition q).choose_spec.choose_spec

private theorem unique_power (a b x y : ℕ) (ox : x%2=1) (oy : y%2=1)
    (eq : 2^a*x=2^b*y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b =>
      rw [pow_zero,one_mul,show 2^(b+1)*y=2*(2^b*y) by rw [pow_succ]; ring] at eq
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero,one_mul,show 2^(a+1)*x=2*(2^a*x) by rw [pow_succ]; ring] at eq
      omega
    | succ b =>
      rw [show 2^(a+1)*x=2*(2^a*x) by rw [pow_succ]; ring,
          show 2^(b+1)*y=2*(2^b*y) by rw [pow_succ]; ring] at eq
      obtain ⟨h,e⟩ := ih b (by omega)
      exact ⟨by omega,e⟩

theorem identified (q h u : ℕ) (odd : Odd u) (eq : 3*q+1=2^h*u) :
    height q=h ∧ core q=u ∧ rho q=3^h*u := by
  obtain ⟨a,b⟩ := unique_power (height q) h (core q) u (Nat.odd_iff.mp (parts q).1)
    (Nat.odd_iff.mp odd) ((parts q).2.symm.trans eq)
  exact ⟨a,b,by rw [rho,a,b]⟩

def negMag (a : ℕ) := if a%2=0 then a/2 else (3*a-1)/2
def trace : ℕ → ℕ → ℕ × ℕ
  | 0,a => (a,0)
  | t+1,a => let z := trace t (negMag a); (z.1,a%2+z.2)

private theorem complement (t x a w : ℕ) (eq : x+a=2^t*w) :
    landing t x+(trace t a).1=3^((trace t a).2)*w := by
  induction t generalizing x a w with
  | zero => simpa [landing,trace] using eq
  | succ t ih =>
    rw [show 2^(t+1)*w=2*(2^t*w) by rw [pow_succ]; ring] at eq
    have bits : x%2=a%2 := by omega
    have st : shortcut x+negMag a=2^t*(3^(a%2)*w) := by
      by_cases ev : a%2=0
      · rw [negMag,if_pos ev,shortcut,if_pos (by omega),ev]; simp; omega
      · have od : a%2=1 := by omega
        rw [negMag,if_neg ev,shortcut,if_neg (by omega),od,pow_one,
          show 2^t*(3*w)=3*(2^t*w) by ring]
        omega
    have v := ih (shortcut x) (negMag a) (3^(a%2)*w) st
    simp only [landing,trace,pow_add]
    nlinarith only [v]

private theorem pow_part (N t : ℕ) (ht : t≤N) : 2^N=2^t*2^(N-t) := by
  rw [←pow_add,show t+(N-t)=N by omega]

theorem lifted (N t a p x u : ℕ) (fit : t≤N) (form : x+a=2^N*u)
    (word : trace t a=(1,p)) : landing t x=3^p*(2^(N-t)*u)-1 := by
  rw [pow_part N t fit,Nat.mul_assoc] at form
  have r := complement t x a (2^(N-t)*u) form
  rw [word] at r
  change landing t x+1=3^p*(2^(N-t)*u) at r
  omega

theorem rise_prefix (d p u : ℕ) (fit : p≤d) (pos : 0<u) :
    landing p (U d u)=3^p*(2^(d-p)*u)-1 := by
  rw [U,pow_part d p fit,Nat.mul_assoc]
  exact (CollatzMersenneShadow.climb _ _ (by positivity)).1

def Valid (a p E p' F : ℕ) : Prop :=
  a≤2^(p+E) ∧ trace (p+E) a=(1,p) ∧ trace (p'+F) (3*a)=(1,p')
instance (a p E p' F : ℕ) : Decidable (Valid a p E p' F) := by unfold Valid; infer_instance

def gate (N u a : ℕ) := 2^N*u-a

theorem arms (N u a p E p' F : ℕ) (pos : 0<u) (data : Valid a p E p' F)
    (low : p+E≤N) (high : p'+F≤N) :
    landing (p+E) (gate N u a)=landing p (U (N-E) u) ∧
    landing (p'+F) (3*gate N u a)=landing (p'+1) (U (N-F+1) u) := by
  have room := data.1.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) low)
  have extra := Nat.mul_le_mul_left (2^N) pos
  have form : gate N u a+a=2^N*u := by dsimp only [gate]; omega
  have top : 3*gate N u a+3*a=2^N*(3*u) := by nlinarith only [form]
  constructor
  · rw [lifted N (p+E) a p _ u low form data.2.1,rise_prefix (N-E) p u (by omega) pos,
        show N-E-p=N-(p+E) by omega]
  · rw [lifted N (p'+F) (3*a) p' _ (3*u) high top data.2.2,
        rise_prefix (N-F+1) (p'+1) u (by omega) pos,
        show N-F+1-(p'+1)=N-(p'+F) by omega,pow_succ]
    ring_nf

theorem same {x y a b : ℕ} (hit : landing a x=landing b y) : Good x ↔ Good y := by
  rw [landing_good a x,landing_good b y,hit]

theorem use_gate (N u a p E p' F : ℕ) (pos : 0<u) (data : Valid a p E p' F)
    (low : p+E≤N) (high : p'+F≤N) (law : Phi (gate N u a)) :
    Good (U (N-E) u) → Good (U (N-F+1) u) := by
  obtain ⟨l,r⟩ := arms N u a p E p' F pos data low high
  exact fun g => (same r).mp (law ((same l).mpr g))

theorem seed409 : Valid 409 16 18 3 12 := by decide +kernel
theorem seed273 : Valid 273 17 18 4 12 := by decide +kernel
theorem seed57 : Valid 57 9 11 1 8 := by decide +kernel
theorem seed43 : Valid 43 1 6 12 14 := by decide +kernel

theorem pair_good (j u : ℕ) (pos : 0<u) (tag : 3^j*u%4=3) :
    Good (U j u) ↔ Good (U (j+1) u) := same (adjacent j u pos tag)

theorem down_good (j u : ℕ) (pos : 0<u) (fit : 2≤j) (law : Phi (U (j+1) u)) :
    Good (U (j+1) u) → Good (U j u) := fun g => (same (switched j u fit pos)).mp (law g)

private theorem halves (t u : ℕ) : landing t (2^t*u)=u := by
  induction t with
  | zero => simp [landing]
  | succ t ih =>
    rw [show 2^(t+1)*u=2*(2^t*u) by rw [pow_succ]; ring,landing]
    simpa [shortcut] using ih

theorem lower_clock (q h u : ℕ) (tag : Eligible q) (fit : 1≤h)
    (form : 3*q+1=2^h*u) : landing h q=u := by
  cases h with
  | zero => omega
  | succ h =>
    dsimp [Eligible] at tag
    rw [show 2^(h+1)*u=2*(2^h*u) by rw [pow_succ]; ring] at form
    rw [landing,shortcut,if_neg (by omega),show (3*q+1)/2=2^h*u by omega,halves]

theorem one_rank (b : ℕ) (tag : b%12=7) :
    Eligible b ∧ height b=1 ∧ 2*rho b=9*b+3 := by
  have h := identified b 1 ((3*b+1)/2) (Nat.odd_iff.mpr (by omega))
    (by change 3*b+1=2*((3*b+1)/2); omega)
  exact ⟨by dsimp [Eligible]; omega,h.1,by rw [h.2.2]; norm_num; omega⟩

end CollatzCrest
