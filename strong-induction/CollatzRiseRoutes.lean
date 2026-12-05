import CollatzCrossingBox
import CollatzNormalizedCatalogue

/-! Ordinary meetings and their common height for scaled Mersenne starts. -/
namespace CollatzRiseRoutes
open CollatzStrongInduction CollatzExactDepth CollatzMersenneHeight
set_option autoImplicit false
set_option maxHeartbeats 3000000

def U (k u : ℕ) := 2^k*u-1

theorem growth (t x : ℕ) : 2^t*(landing t x+1)≤3^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [landing]
  | succ t ih =>
    have step : 2*(shortcut x+1)≤3*(x+1) := by unfold shortcut; split <;> omega
    rw [landing,pow_succ 2 t,pow_succ 3 t]
    nlinarith only [ih (shortcut x),Nat.mul_le_mul_left (3^t) step]

theorem early_stays (e t x : ℕ) (hx : x<2^e) (ht : t≤e) : Stays (3^e-1) t x := by
  intro i hi
  have part : i+(e-i)=e := by omega
  have B := growth i x
  have p2 : 2^e=2^i*2^(e-i) := by rw [←pow_add,part]
  have le : 2^i*(landing i x+1)≤2^i*3^e := calc
    _ ≤ 3^i*(x+1) := B
    _ ≤ 3^i*2^e := Nat.mul_le_mul_left _ (by omega)
    _ = 2^i*(3^i*2^(e-i)) := by rw [p2]; ring
    _ ≤ 2^i*(3^i*3^(e-i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 2≤3) _))
    _ = _ := by rw [←pow_add,part]
  have := Nat.le_of_mul_le_mul_left le (by positivity : 0<(2:ℕ)^i)
  omega

theorem through (q B t x : ℕ) (inside : Stays B t x) :
    Route q B x ↔ Route q B (landing t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have here := inside 0 (by omega)
    have next := inside 1 (by omega)
    change x≤B at here; change shortcut x≤B at next
    have one : Route q B x ↔ Route q B (shortcut x) :=
      ⟨fun p => Route.forward p next,fun p => Route.backward p here⟩
    exact one.trans (ih (shortcut x) (fun i h => inside (i+1) (by omega)))

theorem meeting (q e x y s t : ℕ) (hx : x<2^e) (hy : y<2^e) (hs : s≤e) (ht : t≤e)
    (eq : landing s x=landing t y) : Route q (3^e-1) x ↔ Route q (3^e-1) y := by
  rw [through q _ s x (early_stays e s x hx hs),through q _ t y (early_stays e t y hy ht),eq]

/-- Both arms end at (3^(k+1)*u-1)/4. -/
theorem adjacent (k u : ℕ) (pos : 0<u) (phase : (3^k*u)%4=3) :
    landing (k+2) (U k u)=landing ((k+1)+2) (U (k+1) u) := by
  rw [(clocks k 2 _).1,(clocks (k+1) 2 _).1]
  dsimp only [U]
  rw [(CollatzMersenneShadow.climb k u pos).1,(CollatzMersenneShadow.climb (k+1) u pos).1,
    pow_succ 3 k,show 3^k*3*u=3*(3^k*u) by ring]
  simp only [landing,shortcut]; split_ifs <;> omega

theorem switched (k u : ℕ) (fit : 2≤k) (pos : 0<u) :
    landing 3 (3*U (k+1) u)=landing 2 (U k u) := by
  let a := 2^(k-2)*u
  have ap : 0<a := by dsimp [a]; positivity
  have p : 2^k*u=4*a := by
    conv_lhs => rw [show k=2+(k-2) by omega,pow_add]
    dsimp [a]; ring
  have p' : 2^(k+1)*u=8*a := by rw [pow_succ]; nlinarith only [p]
  dsimp only [U]; rw [p,p']
  have h := CollatzNormalizedCatalogue.triple_switch a ap
  exact h.1.trans h.2.symm

theorem common_gate (n : ℕ) (tag : n%16=15) :
    landing 7 (3*(24*n+19))=(81*n+65)/16 ∧ landing 4 n=(81*n+65)/16 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem minus_five (a : ℕ) (pos : 0<a) : landing 3 (8*a-5)=9*a-5 := by
  simp only [landing,shortcut]; split_ifs <;> omega

theorem minus_five_blocks (r v : ℕ) (pos : 0<v) (fit : 5≤8^r*v) :
    landing (3*r) (8^r*v-5)=9^r*v-5 := by
  induction r generalizing v with
  | zero => simp [landing]
  | succ r ih =>
    have ap : 0<8^r*v := by positivity
    rw [show 3*(r+1)=3+3*r by omega,(clocks 3 (3*r) _).1,
      show 8^(r+1)*v=8*(8^r*v) by rw [pow_succ]; ring,minus_five _ ap,
      show 9*(8^r*v)=8^r*(9*v) by ring,ih (9*v) (by omega) (by nlinarith only [ap]),
      pow_succ]; ring_nf

end CollatzRiseRoutes
