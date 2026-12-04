import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive Collatz starts with prescribed first arrival

The general theorem `cofinite_from_fusion` takes any supplied counted-fusion
template to every positive ternary unit at every sufficiently late ordinary clock.
The explicit theorem is `five_at_every_clock`. For every positive target
not divisible by three and every ordinary time h >= 68 it produces five
consecutive inputs. All five stay strictly above the target until step h,
and all five use exactly four odd steps before reaching it.
-/

namespace CollatzFirstHitBlocks

def ordinary (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

def value : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => value j (ordinary x)

def ordinaryOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => x % 2 + ordinaryOdds j (ordinary x)

/-- A genuine ordinary path. Its indices are source, endpoint, clock, odd steps.
Every state before the endpoint exceeds b. -/
inductive Safe (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Safe b x x 0 0
  | halve {x y h q : ℕ} (hi : b < 2*x) (tail : Safe b x y h q) :
      Safe b (2*x) y (h+1) q
  | triple {x y h q : ℕ} (hx : x % 2 = 1) (hi : b < x)
      (tail : Safe b (3*x+1) y h q) : Safe b x y (h+1) (q+1)

theorem Safe.spec {b x y h q : ℕ} (p : Safe b x y h q) :
    value h x = y ∧ ordinaryOdds h x = q ∧ ∀ j < h, b < value j x := by
  induction p with
  | nil => simp [value, ordinaryOdds]
  | @halve x y h q hi tail ih =>
    have he : ordinary (2*x) = x := by simp [ordinary]
    refine ⟨by simpa [value, he] using ih.1,
      by simpa [ordinaryOdds, he] using ih.2.1, ?_⟩
    intro j hj
    cases j with
    | zero => exact hi
    | succ j => simpa [value, he] using ih.2.2 j (by omega)
  | @triple x y h q hx hi tail ih =>
    have he : ordinary x = 3*x+1 := by simp [ordinary, hx]
    refine ⟨by simpa [value, he] using ih.1,
      by rw [ordinaryOdds, he, hx, ih.2.1, Nat.add_comm], ?_⟩
    intro j hj
    cases j with
    | zero => exact hi
    | succ j => simpa [value, he] using ih.2.2 j (by omega)

theorem Safe.join {b x y z h k q r : ℕ} (p : Safe b x y h q) (tail : Safe b y z k r) :
    Safe b x z (h+k) (q+r) := by
  induction p with
  | nil => simpa using tail
  | halve hi _ ih =>
    have p' := Safe.halve hi (ih tail)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p'
  | triple hx hi _ ih =>
    have p' := Safe.triple hx hi (ih tail)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p'

theorem halve_power (b u e : ℕ) (hu : 0 < u) (hb : b ≤ u) :
    Safe b (2^e*u) u e 0 := by
  induction e with
  | zero => simpa using Safe.nil (b := b) u
  | succ e ih =>
    have hle : u ≤ 2^e*u := by nlinarith [Nat.one_le_two_pow (n := e)]
    have he : 2^(e+1)*u = 2*(2^e*u) := by rw [pow_succ]; ring
    rw [he]
    exact Safe.halve (by omega) ih

def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def land : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => land t (shortcut x)

def grade : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => x % 2 + grade t (shortcut x)

/-- An entire affine cylinder follows the prescribed ordinary prefix above the target. -/
theorem safe_lift (t x z b : ℕ) (hz : b < z) :
    Safe b (x+2^t*z) (land t x+3^(grade t x)*z) (t+grade t x) (grade t x) := by
  induction t generalizing x z with
  | zero => simpa [land, grade] using Safe.nil (b := b) (x+z)
  | succ t ih =>
    have hlarge : z ≤ 2^t*z := by nlinarith [Nat.one_le_two_pow (n := t)]
    by_cases hx : x % 2 = 0
    · have he : x+2^(t+1)*z = 2*(x/2+2^t*z) := by
        rw [pow_succ]; nlinarith [show 2*(x/2)=x by omega]
      have p := Safe.halve (b := b) (x := x/2+2^t*z) (by omega) (ih (x/2) z hz)
      simpa [he, land, grade, shortcut, hx, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using p
    · let n := x+2^(t+1)*z
      let u := (3*x+1)/2
      have hx' : x % 2 = 1 := by omega
      have hn : n = x + 2*(2^t*z) := by dsimp [n]; rw [pow_succ]; ring
      have he : 3*n+1 = 2*(u+2^t*(3*z)) := by
        have hu : 2*u = 3*x+1 := by dsimp [u]; omega
        rw [hn]; nlinarith
      have p := Safe.halve (b := b) (x := u+2^t*(3*z)) (by omega)
        (ih u (3*z) (by omega))
      rw [← he] at p
      have p' := Safe.triple (x := n) (by omega) (by omega) p
      have hg : grade (t+1) x = grade t u + 1 := by
        simp [grade, shortcut, hx', u, Nat.add_comm]
      have hl : land (t+1) x = land t u := by simp [land, shortcut, hx, u]
      rw [hg, hl, pow_succ]
      convert p' using 1 <;> ring

/-- The one-odd-step ending. N, the common landing, equals 2^a*u; u takes the
last odd step then f halvings. The final halving is the first arrival at or below b. -/
theorem one_odd_finish {b a f N : ℕ} (hb : 0 < b) (hf : 3 ≤ f)
    (h : 3*N + 2^a = 2^(a+f)*b) : Safe b N b (a+1+f) 1 := by
  have hpow : 8 ≤ 2^f := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  have hbig : 8*b ≤ 2^f*b := Nat.mul_le_mul_right b hpow
  have hpred : 2^f*b-1+1=2^f*b := by omega
  have hfac : 2^a*(2^f*b-1) = 3*N := by
    rw [pow_add] at h
    nlinarith [congrArg (fun v : ℕ => 2^a*v) hpred]
  have hcop : ¬ 3 ∣ 2^a := by
    intro hd
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hd : 3 ∣ 2^a*(2^f*b-1) := ⟨N,hfac⟩
  obtain ⟨u, hu⟩ := (Nat.prime_three.dvd_mul.mp hd).resolve_left hcop
  have hu' : 3*u+1 = 2^f*b := by omega
  have hNu : 2^a*u = N := by rw [hu] at hfac; nlinarith
  have hodd : u % 2 = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, f = j+1 := ⟨f-1, by omega⟩
    have hev : 2^f*b = 2*(2^j*b) := by rw [hj, pow_succ]; ring
    omega
  have hgt : b < u := by omega
  have tail := halve_power b b f hb (le_refl _)
  rw [← hu'] at tail
  have p := (halve_power b u a (by omega) hgt.le).join (Safe.triple hodd hgt tail)
  simpa [hNu, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p

/-- The clock and the odd count are shared by the full lifted block. -/
theorem splice_block {D t x y q z a f b : ℕ}
    (fusion : ∀ i : Fin D, land t (x+i.val)=y ∧ grade t (x+i.val)=q)
    (hb : 0 < b) (hz : b < z) (hf : 3 ≤ f)
    (hfinish : 3*(y+3^q*z)+2^a = 2^(a+f)*b) (i : Fin D) :
    Safe b (x+2^t*z+i.val) b ((t+q)+(a+1+f)) (q+1) := by
  have p := safe_lift t (x+i.val) z b hz
  rw [(fusion i).1,(fusion i).2] at p
  have hsrc : x+i.val+2^t*z=x+2^t*z+i.val := by omega
  rw [hsrc] at p
  exact p.join (one_odd_finish hb hf hfinish)

theorem template_five : ∀ i : Fin 5, land 8 (98+i.val) = 11 ∧ grade 8 (98+i.val) = 3 := by
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem units_81 : ∀ r : Fin 81, r.val % 3 ≠ 0 → ∃ a : Fin 54, 2^a.val % 81 = r.val := by
  decide

theorem five_at_every_clock (b h : ℕ) (hb : 0 < b) (hunit : ¬ 3 ∣ b) (hh : 68 ≤ h) :
    ∃ n, ∀ i : Fin 5, value h (n+i.val) = b ∧ ordinaryOdds h (n+i.val) = 4 ∧
      ∀ j < h, b < value j (n+i.val) := by
  let E := h-12
  have hE : 56 ≤ E := by dsimp [E]; omega
  let Y := 2^E*b
  have hP : 2^56 ≤ 2^E := Nat.pow_le_pow_right (by decide : 0 < 2) hE
  have hY : 72057594037927936*b ≤ Y := Nat.mul_le_mul_right b hP
  have hnd : ¬ 3 ∣ Y := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h2 | h3
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)
    · exact hunit h3
  let r : Fin 81 := ⟨(Y-33)%81, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by dsimp [r]; omega
  obtain ⟨a,ha⟩ := units_81 r hr
  change 2^a.val % 81 = (Y-33)%81 at ha
  have hA : 2^a.val ≤ 2^53 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  let z := (Y-33-2^a.val)/81
  have heq : 81*z+33+2^a.val=Y := by
    dsimp [z]; norm_num at hA; omega
  have hz : b < z := by norm_num at hA; omega
  have hsplit : a.val + (E-a.val) = E := by omega
  have hsuf : 3*(11+27*z)+2^a.val = 2^(a.val+(E-a.val))*b := by
    rw [hsplit]; change _ = Y; omega
  have pend := one_odd_finish hb (show 3 ≤ E-a.val by omega) hsuf
  refine ⟨98+256*z, ?_⟩
  intro i
  obtain ⟨hl, hg⟩ := template_five i
  have p := safe_lift 8 (98+i.val) z b hz
  rw [hl,hg] at p
  norm_num at p
  have p' := p.join pend
  have clock : 11+(a.val+1+(E-a.val)) = h := by dsimp [E] at *; omega
  rw [clock] at p'
  have hs : 98+i.val+256*z = 98+256*z+i.val := by omega
  simpa only [hs, Nat.reduceAdd] using p'.spec

theorem clock_add (a c x : ℕ) :
    value (a+c) x = value c (value a x) ∧
    ordinaryOdds (a+c) x = ordinaryOdds a x + ordinaryOdds c (value a x) := by
  induction a generalizing x with
  | zero => simp [value, ordinaryOdds]
  | succ a ih =>
    obtain ⟨hv, ho⟩ := ih (ordinary x)
    rw [Nat.succ_add]
    simp only [value, ordinaryOdds, hv, ho, Nat.add_assoc]
    constructor <;> trivial

private theorem prefix_clock (t x : ℕ) :
    value (t+grade t x) x = land t x ∧ ordinaryOdds (t+grade t x) x = grade t x := by
  induction t generalizing x with
  | zero => simp [value, ordinaryOdds, land, grade]
  | succ t ih =>
    let u := shortcut x
    have hi := ih u
    by_cases he : x % 2 = 0
    · have ho : ordinary x = u := by simp [ordinary, u, shortcut, he]
      have hg : grade (t+1) x = grade t u := by simp [u, grade, he]
      have hclock : t+1+grade t u = (t+grade t u)+1 := by omega
      rw [hg,hclock]
      simpa only [value, ordinaryOdds, ho, he, Nat.zero_add, land] using hi
    · have hp : x % 2 = 1 := by omega
      have h1 : ordinary x = 3*x+1 := by simp [ordinary, he]
      have h2 : ordinary (3*x+1) = u := by
        simp [ordinary, u, shortcut, he, show (3*x+1)%2=0 by omega]
      have hg : grade (t+1) x = grade t u+1 := by simp [grade, u, hp, Nat.add_comm]
      have hclock : t+1+(grade t u+1)=(t+grade t u)+1+1 := by omega
      rw [hg,hclock]
      simp only [value, ordinaryOdds, h1, h2, hp, show (3*x+1)%2=0 by omega, Nat.zero_add, land]
      exact ⟨hi.1, by rw [hi.2, Nat.add_comm]⟩

private theorem lift_data (t x z : ℕ) :
    value (t+grade t x) (x+2^t*z) = land t x+3^(grade t x)*z ∧
      ordinaryOdds (t+grade t x) (x+2^t*z) = grade t x := by
  by_cases hz : z = 0
  · simpa [hz] using prefix_clock t x
  · have p := (safe_lift t x z 0 (by omega)).spec
    exact ⟨p.1, p.2.1⟩

private theorem grade_le (t x : ℕ) : grade t x ≤ t := by
  induction t generalizing x with
  | zero => simp [grade]
  | succ t ih =>
    rw [grade]
    have := ih (shortcut x)
    omega

private theorem odds_mono {a h : ℕ} (x : ℕ) (hle : a ≤ h) :
    ordinaryOdds a x ≤ ordinaryOdds h x := by
  have hh := (clock_add a (h-a) x).2
  rw [show a+(h-a)=h by omega] at hh
  omega

private theorem all_halvings {t x : ℕ} (h : ordinaryOdds t x = 0) :
    2^t * value t x = x := by
  induction t generalizing x with
  | zero => simp [value]
  | succ t ih =>
    rw [ordinaryOdds] at h
    have he : x % 2 = 0 := by omega
    have ht := ih (x := ordinary x) (by omega)
    rw [value, pow_succ]
    have hz : 2*(ordinary x)=x := by simp [ordinary, he]; omega
    nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem five_low_bits :
    ∀ r : Fin 512, (∀ i : Fin 5, grade 9 (r.val+i.val) ≤ 3) → r.val = 354 := by
  decide

/-- Even without a first-arrival assumption, three odd steps force one starting block. -/
theorem three_odd_necessary {n b h : ℕ} (hh : 18 ≤ h)
    (hits : ∀ i : Fin 5, value h (n+i.val) = b ∧ ordinaryOdds h (n+i.val) ≤ 3) :
    ∃ z, n = 98+256*z ∧ 2^(h-11)*b = 11+27*z ∧
      ∀ i : Fin 5, ordinaryOdds h (n+i.val) = 3 := by
  let r : Fin 512 := ⟨n%512,Nat.mod_lt _ (by decide)⟩
  have hn : n = r.val+512*(n/512) := (Nat.mod_add_div n 512).symm
  have hr : r.val=354 := five_low_bits r (by
    intro i
    have hd := (lift_data 9 (r.val+i.val) (n/512)).2
    have hl := grade_le 9 (r.val+i.val)
    have hs : r.val+i.val+2^9*(n/512)=n+i.val := by norm_num; omega
    rw [hs] at hd
    exact hd ▸ (le_trans (odds_mono (n+i.val) (show 9+grade 9 (r.val+i.val) ≤ h by omega)) (hits i).2))
  let z := 1+2*(n/512)
  have form : n=98+256*z := by dsimp [z]; omega
  have pre : ∀ i : Fin 5, value 11 (n+i.val)=11+27*z ∧ ordinaryOdds 11 (n+i.val)=3 := by
    intro i
    have ht := lift_data 8 (98+i.val) z
    rw [(template_five i).1,(template_five i).2] at ht
    norm_num at ht
    have hs : 98+i.val+256*z=n+i.val := by omega
    simpa only [hs] using ht
  have hpart := clock_add 11 (h-11) n
  rw [show 11+(h-11)=h by omega] at hpart
  have hp : value 11 n=11+27*z ∧ ordinaryOdds 11 n=3 := by simpa using pre 0
  have h0 : value h n=b ∧ ordinaryOdds h n≤3 := by simpa using hits 0
  rw [hp.1, hp.2] at hpart
  have htail : ordinaryOdds (h-11) (11+27*z) = 0 := by omega
  have ht := all_halvings htail
  rw [← hpart.1, h0.1] at ht
  refine ⟨z,form,ht,fun i => ?_⟩
  have hi := odds_mono (n+i.val) (show 11 ≤ h by omega)
  have hu := (hits i).2
  rw [(pre i).2] at hi
  omega

theorem three_odd_sufficient (b h : ℕ) (hb : 0 < b) (hh : 68 ≤ h)
    (hc : (2^(h-11)*b)%27 = 11) :
    ∃ n, ∀ i : Fin 5, value h (n+i.val) = b ∧ ordinaryOdds h (n+i.val) = 3 ∧
      ∀ j < h, b < value j (n+i.val) := by
  let y := 2^(h-11)*b
  let z := y/27
  have he : y = 11+27*z := by
    change y%27=11 at hc
    dsimp [z]; omega
  have hpow : 2^7 ≤ 2^(h-11) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hlarge : 128*b ≤ y := Nat.mul_le_mul_right b hpow
  have hz : b < z := by omega
  have tail := halve_power b b (h-11) hb (le_refl _)
  change Safe b y b (h-11) 0 at tail
  rw [he] at tail
  refine ⟨98+256*z,fun i => ?_⟩
  have p := safe_lift 8 (98+i.val) z b hz
  rw [(template_five i).1,(template_five i).2] at p
  norm_num at p
  have hp := p.join tail
  rw [show 11+(h-11)=h by omega] at hp
  have hs : 98+i.val+256*z=98+256*z+i.val := by omega
  simpa only [hs,Nat.add_zero] using hp.spec

theorem three_budget_iff (b h : ℕ) (hb : 0 < b) (hh : 68 ≤ h) :
    (∃ n, ∀ i : Fin 5, value h (n+i.val) = b ∧ ordinaryOdds h (n+i.val) ≤ 3) ↔
    (2^(h-11)*b)%27=11 := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨z, _, he, _⟩ := three_odd_necessary (by omega) hn
    omega
  · intro hc
    obtain ⟨n,hn⟩ := three_odd_sufficient b h hb hh hc
    exact ⟨n, fun i => ⟨(hn i).1, (hn i).2.1.le⟩⟩

private theorem reduce_mod_27 (k : ℕ) : 2^k % 27 = 2^(k % 18) % 27 := by
  have hu := Nat.ModEq.pow (k / 18) (by decide : 2^18 ≡ 1 [MOD 27])
  have hm := Nat.ModEq.mul_left (2^(k%18)) hu
  calc
    2^k % 27 = (2^(k%18)*(2^18)^(k/18))%27 := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = _ := by simpa [Nat.ModEq] using hm

theorem target_one_clock (h : ℕ) (hh : 68 ≤ h) :
    (∃ n, ∀ i : Fin 5, value h (n+i.val) = 1 ∧ ordinaryOdds h (n+i.val) ≤ 3) ↔
    h%18=6 := by
  rw [three_budget_iff 1 h (by decide) hh, Nat.mul_one, reduce_mod_27]
  have tab : ∀ r : Fin 18, 2^r.val%27=11 ↔ r.val=13 := by decide
  have hr := tab ⟨(h-11)%18, Nat.mod_lt _ (by decide)⟩
  change 2^((h-11)%18)%27=11 ↔ (h-11)%18=13 at hr
  rw [hr]
  omega

theorem multiple_three_origin (h x : ℕ) (hd : 3 ∣ value h x) :
    x = 2^h * value h x := by
  induction h generalizing x with
  | zero => simp [value]
  | succ h ih =>
    change 3 ∣ value h (ordinary x) at hd
    have htail := ih (ordinary x) hd
    obtain ⟨b,hb⟩ := hd
    have hm : 3 ∣ ordinary x := ⟨2^h*b,by rw [htail,hb]; ring⟩
    have hx : x % 2 = 0 := by
      by_contra ho
      simp [ordinary,ho] at hm
      omega
    have hh : 2*ordinary x=x := by simp [ordinary,hx]; omega
    rw [value,pow_succ]
    nlinarith

/-- The powers used for the clock adjustment cover exactly the ternary units. -/
theorem ternary_power_cover (q n : ℕ) (hn : ¬ 3 ∣ n) :
    ∃ a < 2*3^q, 2^a ≡ n [MOD 3^(q+1)] := by
  let M := 3^(q+1)
  have htwo : Nat.Coprime 2 M := (by decide : Nat.Coprime 2 3).pow_right _
  let g := ZMod.unitOfCoprime 2 htwo
  have hg : (g : ZMod M) = 2 := by simp [g]
  have hfour : orderOf (g^2) = 3^q := by
    rw [← orderOf_units]
    simp only [Units.val_pow_eq_pow_val, hg]
    convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) q using 1
    norm_num
  have hp : 2^(orderOf g) ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [← hg, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    rfl
  have h3 : 2^(orderOf g) ≡ 1 [MOD 3] := hp.of_dvd (dvd_pow_self 3 (by omega))
  have he : 2 ∣ orderOf g := by
    by_contra h
    have hc : orderOf g = 2*(orderOf g / 2)+1 := by omega
    have h4 := Nat.ModEq.pow (orderOf g / 2) (by decide : 2^2 ≡ 1 [MOD 3])
    have hh := Nat.ModEq.mul_right 2 h4
    have h' : 2^(orderOf g) ≡ 2 [MOD 3] := by
      nth_rw 1 [hc]
      rw [pow_succ, pow_mul]
      simpa using hh
    exact (by decide : ¬ 1 ≡ 2 [MOD 3]) (h3.symm.trans h')
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) he] at hfour
  have horder : orderOf g = 2*3^q := by omega
  let f : Fin (2*3^q) → (ZMod M)ˣ := fun i => g^i.val
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g)
    · exact horder.symm ▸ i.isLt
    · exact horder.symm ▸ j.isLt
    · exact hij
  have hcard : Fintype.card (Fin (2*3^q)) = Fintype.card (ZMod M)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient]
    dsimp [M]
    rw [Nat.totient_prime_pow_succ Nat.prime_three]
    simp [Nat.mul_comm]
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩).2
  have hunit : Nat.Coprime n M := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right _
  obtain ⟨i,hi⟩ := hsurj (ZMod.unitOfCoprime n hunit)
  refine ⟨i.val, i.isLt, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  have h := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hi
  simpa [f, g, ZMod.coe_unitOfCoprime] using h

/-- One extra odd step takes a counted-fusion block to *every* positive ternary
unit at *every* late ordinary clock. The onset is independent of the target. -/
theorem cofinite_from_fusion {D t x y q : ℕ}
    (fusion : ∀ i : Fin D, land t (x+i.val)=y ∧ grade t (x+i.val)=q) :
    ∃ H, ∀ h ≥ H, ∀ b, 0 < b → ¬ 3 ∣ b →
      ∃ n, ∀ i : Fin D, value h (n+i.val)=b ∧ ordinaryOdds h (n+i.val)=q+1 ∧
        ∀ j < h, b < value j (n+i.val) := by
  let P := 2*3^q
  let m := 3^(q+1)
  let K := 3*y+2^P+2*m+P+8
  refine ⟨t+q+1+K, ?_⟩
  intro h hh b hb hu
  let E := h-(t+q+1)
  have hE : K ≤ E := by dsimp [E]; omega
  have hp : K ≤ 2^E := le_trans hE (Nat.lt_two_pow_self.le)
  let Y := 2^E*b
  have hY := Nat.mul_le_mul_right b hp
  change K*b ≤ Y at hY
  have hY' : K ≤ Y := le_trans (by simpa using Nat.mul_le_mul_left K hb) hY
  have hnd : ¬ 3 ∣ Y := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h2 | h3
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h2)
    · exact hu h3
  have hy : 3*y ≤ Y := by
    calc
      3*y ≤ 3*y+(2^P+2*m+P+8) := Nat.le_add_right ..
      _ = K := by dsimp only [K]; omega
      _ ≤ Y := hY'
  have harg : ¬ 3 ∣ Y-3*y := by omega
  obtain ⟨a,ha,hcon⟩ := ternary_power_cover q (Y-3*y) harg
  change a < P at ha
  have hap : 2^a ≤ 2^P := Nat.pow_le_pow_right (by decide : 0 < 2) ha.le
  have hlow : 2^a ≤ Y-3*y := by dsimp [K] at hY'; omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' hlow).mp hcon
  change Y-3*y-2^a=m*z at hz
  have hsum : m*z+3*y+2^a=Y := by omega
  have hmaj : 3*y+2^a+m*(b+1) ≤ Y := by
    dsimp [K] at hY
    have h1 := Nat.mul_le_mul_left (3*y+2^P+m) hb
    nlinarith only [hY, h1, hap, Nat.zero_le (P*b), Nat.zero_le b]
  have hsmall : b < z := by
    by_contra hnot
    have hc := Nat.mul_le_mul_left m (show z ≤ b by omega)
    have hm : 0 < m := by dsimp [m]; positivity
    nlinarith only [hc, hmaj, hsum, hm]
  have hpad : P+8 ≤ E := by
    calc
      P+8 ≤ (3*y+2^P+2*m)+(P+8) := Nat.le_add_left ..
      _ = K := by dsimp only [K]; omega
      _ ≤ E := hE
  have hlong : 3 ≤ E-a := by omega
  have hsplit : a+(E-a)=E := by omega
  have hfin : 3*(y+3^q*z)+2^a=2^(a+(E-a))*b := by
    rw [hsplit]; change _ = Y
    dsimp [m] at hsum
    rw [pow_succ] at hsum
    nlinarith only [hsum]
  refine ⟨x+2^t*z,fun i => ?_⟩
  have hpath := splice_block fusion hb hsmall hlong hfin i
  have clock : (t+q)+(a+1+(E-a))=h := by dsimp [E] at *; omega
  rw [clock] at hpath
  exact hpath.spec

end CollatzFirstHitBlocks
