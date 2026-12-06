import Mathlib.Tactic

/-! The integer interval used in the all-word reverse search, its attained
    six-step example, and the ordinary core switch used for density. -/
namespace CollatzSizeFirst
set_option autoImplicit false

def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def state (z : ℕ) : ℕ → ℕ
  | 0 => z
  | t+1 => shortcut (state z t)

def odds (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => odds z t + state z t % 2

/-- At a first reverse gain crossing, all forward prefix gains are at
    least one. Dividing these two inequalities bounds the possible starting
    states by a real interval of width at most one third of the odd count. -/
theorem forward_interval (z t : ℕ)
    (gain : ∀ i ≤ t, 2^i ≤ 3^(odds z i)) :
    3^(odds z t)*z ≤ 2^t*state z t ∧
    3*2^t*state z t ≤ (3*z+odds z t)*3^(odds z t) := by
  induction t with
  | zero => simp [state, odds]
  | succ t ih =>
    obtain ⟨lo, hi⟩ := ih (fun i h => gain i (by omega))
    have margin := gain t (by omega)
    by_cases even : state z t % 2 = 0
    · have link : 2*state z (t+1) = state z t := by
        simp only [state, shortcut, if_pos even]
        omega
      have scaled := congrArg (fun y : ℕ => 2^t*y) link
      have count : odds z (t+1) = odds z t := by simp [odds, even]
      rw [count, pow_succ (2:ℕ) t]
      constructor <;> nlinarith only [lo, hi, scaled]
    · have one : state z t % 2 = 1 := by omega
      have link : 2*state z (t+1) = 3*state z t+1 := by
        simp only [state, shortcut, if_neg even]
        omega
      have scaled := congrArg (fun y : ℕ => 2^t*y) link
      have count : odds z (t+1) = odds z t+1 := by simp [odds, one]
      rw [count, pow_succ (2:ℕ) t, pow_succ (3:ℕ) (odds z t)]
      constructor
      · nlinarith only [lo, scaled, Nat.zero_le (2^t)]
      · nlinarith only [hi, scaled, margin]

/-- The attained gain 81/64 at every target equal to 10 modulo 81. -/
theorem six_steps (j : ℕ) :
    state (64*j+7) 6 = 81*j+10 ∧ odds (64*j+7) 6 = 4 := by
  let z := 64*j+7
  have h0 : state z 0 = 64*j+7 := rfl
  have h1 : state z 1 = 96*j+11 := by
    change shortcut (state z 0) = _
    rw [h0, shortcut]; split <;> omega
  have h2 : state z 2 = 144*j+17 := by
    change shortcut (state z 1) = _
    rw [h1, shortcut]; split <;> omega
  have h3 : state z 3 = 216*j+26 := by
    change shortcut (state z 2) = _
    rw [h2, shortcut]; split <;> omega
  have h4 : state z 4 = 108*j+13 := by
    change shortcut (state z 3) = _
    rw [h3, shortcut]; split <;> omega
  have h5 : state z 5 = 162*j+20 := by
    change shortcut (state z 4) = _
    rw [h4, shortcut]; split <;> omega
  have h6 : state z 6 = 81*j+10 := by
    change shortcut (state z 5) = _
    rw [h5, shortcut]; split <;> omega
  refine ⟨h6, ?_⟩
  change odds z 6 = 4
  simp only [odds, h0, h1, h2, h3, h4, h5]
  omega

/-- Exactly one odd departure occurs on both sides of the core switch. -/
theorem core_switch (c : ℕ) (odd : c % 2 = 1) :
    state (4*c+1) 3 = state c 1 ∧ odds (4*c+1) 3 = odds c 1 := by
  have h1 : state (4*c+1) 1 = 6*c+2 := by
    change shortcut (4*c+1) = _
    rw [shortcut]; split <;> omega
  have h2 : state (4*c+1) 2 = 3*c+1 := by
    change shortcut (state (4*c+1) 1) = _
    rw [h1, shortcut]; split <;> omega
  constructor
  · change shortcut (state (4*c+1) 2) = shortcut c
    rw [h2]; simp only [shortcut]; split_ifs <;> omega
  · have h0 : state (4*c+1) 0 = 4*c+1 := rfl
    have hc : state c 0 = c := rfl
    simp only [odds, h2, h1, h0, hc, odd]
    omega

/-- A suffix core gives the multiplicative comparison 10X > 3cM. -/
theorem core_ratio (c u d t : ℕ) (positive : 0 < c) (bound : 3*d*c ≤ 5*2^t) :
    3*c*(4*d*u+3) < 10*(c+2^(t+1)*u) := by
  rw [pow_succ]
  nlinarith only [Nat.mul_le_mul_right u bound, positive]

#print axioms forward_interval
#print axioms six_steps
#print axioms core_switch
#print axioms core_ratio
end CollatzSizeFirst
