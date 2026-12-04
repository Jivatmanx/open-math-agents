import CollatzStrongInduction

/-!
# Reducing the directed Collatz implication to closure under tripling

The imported module defines Good by the ordinary Collatz map. The assumption
TripleThrough is an unproved hypothesis. The concrete orbit identities and the
bound at the time the lower input reaches one are unconditional.
-/
namespace CollatzTransfer
open CollatzStrongInduction

def TripleThrough (B : ℕ) : Prop :=
  ∀ a, Odd a → a ≤ B → Good a → Good (3*a)

private theorem triple_power {B w : ℕ} (steps : TripleThrough B) (hw : Odd w)
    (gw : Good w) (s : ℕ) (bound : 3^s*w ≤ B) : Good (3^(s+1)*w) := by
  induction s with
  | zero => simpa using steps w hw (by simpa using bound) gw
  | succ s ih =>
    have increase : 3^s*w ≤ 3^(s+1)*w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) (Nat.le_succ s))
    have prev := ih (increase.trans bound)
    have oddProduct := ((show Odd (3:ℕ) by decide).pow (n:=s+1)).mul hw
    have next := steps _ oddProduct bound prev
    rwa [show 3*(3^(s+1)*w)=3^(s+1+1)*w by rw [pow_succ 3 (s+1)]; ring] at next

theorem odd_target {w : ℕ} (hw : Odd w) :
    Good (9*w+2) ↔ Good (9*(4*w+1)) := by
  have oddTarget : (9*w+2)%2=1 := by obtain ⟨k,hk⟩ := hw; omega
  have h := (odd_sibling (9*w+2) oddTarget).symm
  rwa [show 4*(9*w+2)+1=9*(4*w+1) by ring] at h

private theorem odd_transfer {B w : ℕ} (steps : TripleThrough B)
    (hw : Odd w) (bound : 12*w+3 ≤ B) (gw : Good w) : Good (9*w+2) := by
  have gS := (odd_sibling w (Nat.odd_iff.mp hw)).mpr gw
  have hS : Odd (4*w+1) := ⟨2*w, by omega⟩
  apply (odd_target hw).mpr
  exact triple_power steps hS gS 1 (by norm_num; omega)

private theorem strip_two (e w : ℕ) : Good (2^e*w) ↔ Good w := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2^(e+1)*w=2*(2^e*w) by rw [pow_succ]; ring]
    exact (even_step _).trans ih

theorem even_four_target (s w : ℕ) :
    Good (9*(4^(s+1)*w)+2) ↔ Good (9*(3^(s+1)*w)+2) := by
  have first := even_index_even_exponent s w
  rw [Nat.mul_assoc 2 (3^(s+2)) w] at first
  have h := first.trans (odd_pair (3^(s+2)*w))
  rwa [show 3*(3^(s+2)*w)+2=9*(3^(s+1)*w)+2 by rw [pow_succ 3 (s+1)]; ring] at h

/-- Every transfer up to z uses ordinary tripling tests on odd inputs bounded
by 12*z+3. This also holds outside the residue class used by strong induction. -/
theorem transfer_of_triples {B z : ℕ} (steps : TripleThrough B) (hz : 0<z)
    (bound : 12*z+3 ≤ B) (gz : Good z) : Good (9*z+2) := by
  by_cases oddZ : Odd z
  · exact odd_transfer steps oddZ bound gz
  obtain ⟨d,w,hw,hshape⟩ := Nat.exists_eq_two_pow_mul_odd (n:=z) (by omega)
  have gw := (strip_two d w).mp (hshape ▸ gz)
  have hd : d ≠ 0 := by
    intro h
    have eq : z=w := by simpa [h] using hshape
    exact oddZ (eq ▸ hw)
  by_cases parity : d%2=1
  · let s := d/2
    have he : d=2*s+1 := by dsimp [s]; omega
    have form : z=2*4^s*w := by rw [hshape,he,pow_succ,pow_mul]; ring
    have leP : 3^s*w ≤ 4^s*w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 3≤4) s)
    rw [form]
    apply (even_index_odd_exponent s w hw).mpr
    exact triple_power steps hw gw s (by rw [form] at bound; nlinarith)
  · let s := d/2-1
    have he : d=2*(s+1) := by dsimp [s]; omega
    have form : z=4^(s+1)*w := by rw [hshape,he,pow_mul]; rfl
    have leP : 3^(s+1)*w ≤ z := by
      rw [form]; exact Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 3≤4) _)
    have inc : 3^s*w ≤ 3^(s+1)*w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) (Nat.le_succ s))
    have gP := triple_power steps hw gw s (by omega)
    have hP := ((show Odd (3:ℕ) by decide).pow (n:=s+1)).mul hw
    rw [form]
    apply (even_four_target s w).mpr
    exact odd_transfer steps hP (by omega) gP

theorem all_iff_tripling : (∀ n, 0<n → Good n) ↔
    (∀ a, Odd a → Good a → Good (3*a)) := by
  constructor
  · intro h a ha _
    obtain ⟨t,ht⟩ := ha
    exact h _ (by omega)
  · intro triple
    apply all_iff_directed.mpr
    intro z hz gz
    exact transfer_of_triples (B:=12*z+3) (fun a ha _ => triple a ha)
      (by omega) (le_refl _) gz

theorem failed_triple_witness {z : ℕ} (hz : 0<z) (gz : Good z) (bad : ¬ Good (9*z+2)) :
    ∃ a, Odd a ∧ a≤12*z+3 ∧ Good a ∧ ¬ Good (3*a) := by
  by_contra! h
  exact bad (transfer_of_triples (B:=12*z+3) (fun a ha hb ga => h a ha hb ga)
    hz (le_refl _) gz)

/-- An infinite arithmetic progression for which both orbits actually merge. -/
theorem merge_six (k : ℕ) :
    landing 6 (46+64*k)=20+27*k ∧ landing 6 (9*(46+64*k)+2)=20+27*k := by
  have l := landing_cylinder 6 46 k
  have r := landing_cylinder 6 416 (9*k)
  have lc : landing 6 46=20 ∧ oddCount 6 46=3 := by decide
  have rc : landing 6 416=20 ∧ oddCount 6 416=1 := by decide
  rw [lc.1,lc.2] at l
  rw [rc.1,rc.2] at r
  constructor
  · exact l
  · rw [show 9*(46+64*k)+2=416+2^6*(9*k) by ring,r]; ring

/-- Here the same transfer recurs with a shorter remaining trajectory for the
known input. The upper and lower inputs each advance twelve shortcut steps. -/
theorem return_twelve (k : ℕ) :
    landing 12 (2830+4096*k)=56+81*k ∧
      landing 12 (9*(2830+4096*k)+2)=9*(56+81*k)+2 := by
  have l := landing_cylinder 12 2830 k
  have r := landing_cylinder 12 25472 (9*k)
  have lc : landing 12 2830=56 ∧ oddCount 12 2830=4 := by decide
  have rc : landing 12 25472=506 ∧ oddCount 12 25472=4 := by decide
  rw [lc.1,lc.2] at l
  rw [rc.1,rc.2] at r
  constructor
  · exact l
  · rw [show 9*(2830+4096*k)+2=25472+2^12*(9*k) by ring,r]; ring

private theorem landing_add (j k x : ℕ) :
    landing (j+k) x = landing k (landing j x) := by
  induction j generalizing x with
  | zero => simp [landing]
  | succ j ih => rw [Nat.succ_add,landing,landing,ih]

private theorem split_five (k : ℕ) :
    landing 5 (46+64*k) ≠ landing 5 (9*(46+64*k)+2) := by
  have l := landing_cylinder 5 46 (2*k)
  have r := landing_cylinder 5 416 (18*k)
  have lc : landing 5 46=40 ∧ oddCount 5 46=3 := by decide
  have rc : landing 5 416=13 ∧ oddCount 5 416=0 := by decide
  rw [lc.1,lc.2] at l
  rw [rc.1,rc.2] at r
  rw [show 9*(46+64*k)+2=416+2^5*(18*k) by ring,r,
    show 46+64*k=46+2^5*(2*k) by ring,l]
  norm_num
  omega

private theorem inverse_small {z : ℕ} (h : 55*z ≡ 34 [MOD 64]) :
    z%64=46 := by
  have a := (by decide : 7*55 ≡ 1 [MOD 64]).mul_right z
  have b := Nat.ModEq.mul_left 7 h
  rw [←Nat.mul_assoc] at b
  simpa [Nat.ModEq] using a.symm.trans b

private theorem inverse_large {z : ℕ} (h : 55*z ≡ 2 [MOD 4096]) :
    z%4096=2830 := by
  have a := (by decide : 1415*55 ≡ 1 [MOD 4096]).mul_right z
  have b := Nat.ModEq.mul_left 1415 h
  rw [←Nat.mul_assoc] at b
  simpa [Nat.ModEq] using a.symm.trans b

/-- The integer 55*z-2 keeps track of the number of twelve-step returns.
Each return divides it by 4096 and multiplies it by the odd number 81. -/
theorem valuation_clocks (j z u : ℕ) (hu : Odd u) (h : 55*z=2+2^(12*j+5)*u) :
    landing (12*j+6) z=landing (12*j+6) (9*z+2) ∧
    landing (12*j+5) z≠landing (12*j+5) (9*z+2) := by
  induction j generalizing z u with
  | zero =>
    obtain ⟨b,hb⟩ := hu
    norm_num at h ⊢
    have hm : 55*z ≡ 34 [MOD 64] := by unfold Nat.ModEq; omega
    have rem := inverse_small hm
    have hz : z=46+64*(z/64) := by omega
    have six := merge_six (z/64)
    have five := split_five (z/64)
    rw [←hz] at six five
    exact ⟨six.1.trans six.2.symm,five⟩
  | succ j ih =>
    have d : 2^(12*(j+1)+5)=4096*2^(12*j+5) := by
      rw [show 12*(j+1)+5=12+(12*j+5) by omega,pow_add]; norm_num
    rw [d,Nat.mul_assoc] at h
    have hm : 55*z ≡ 2 [MOD 4096] := by unfold Nat.ModEq; omega
    have rem := inverse_large hm
    let k := z/4096
    have hz : z=2830+4096*k := by dsimp [k]; omega
    have q : 2^(12*j+5)*u=38+55*k := by rw [hz] at h; omega
    let w := 56+81*k
    have hw : 55*w=2+2^(12*j+5)*(81*u) := by
      rw [show 2^(12*j+5)*(81*u)=81*(2^(12*j+5)*u) by ring,q]
      dsimp [w]; omega
    have sub := ih w (81*u) ((by decide : Odd (81:ℕ)).mul hu) hw
    obtain ⟨hl,hr⟩ := return_twelve k
    rw [←hz] at hl hr
    change landing 12 z=w at hl
    change landing 12 (9*z+2)=9*w+2 at hr
    rw [show 12*(j+1)+6=12+(12*j+6) by omega,
      show 12*(j+1)+5=12+(12*j+5) by omega]
    simpa only [landing_add 12,hl,hr] using sub

theorem first_meeting (j z u : ℕ) (hu : Odd u) (h : 55*z=2+2^(12*j+5)*u) :
    landing (12*j+6) z=landing (12*j+6) (9*z+2) ∧
    ∀ t<12*j+6, landing t z≠landing t (9*z+2) := by
  obtain ⟨meet,prev⟩ := valuation_clocks j z u hu h
  refine ⟨meet,?_⟩
  intro t ht earlier
  apply prev
  let d := 12*j+5-t
  have back : 12*j+5=t+d := by dsimp [d]; omega
  rw [back,landing_add,landing_add,earlier]

theorem transfer_on_valuation (j z u : ℕ) (hu : Odd u) (h : 55*z=2+2^(12*j+5)*u) :
    Good z ↔ Good (9*z+2) := by
  have meet := (valuation_clocks j z u hu h).1
  exact (landing_good (12*j+6) z).trans (meet ▸ (landing_good (12*j+6) (9*z+2)).symm)

theorem every_depth (j : ℕ) : ∃ z u, z%3=2 ∧ Odd u ∧ 55*z=2+2^(12*j+5)*u := by
  let D := 2^(12*j+5)
  let M := 2^(12*j+6)
  have hd : 32≤D := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤12*j+5 by omega)
  have hm : M=2*D := by dsimp only [M,D]; rw [pow_succ]; ring
  have cp : Nat.Coprime M 165 := (by decide : Nat.Coprime 2 165).pow_left _
  obtain ⟨v,hv,hv165⟩ := Nat.chineseRemainder cp (2+D) 110
  have cm : v%M=2+D := (show v%M=(2+D)%M from hv).trans
    (Nat.mod_eq_of_lt (by omega))
  have cn : v%165=110 := hv165
  have e1 := Nat.mod_add_div v M
  have e2 := Nat.mod_add_div v 165
  rw [cm] at e1
  nth_rw 1 [hm] at e1
  rw [cn] at e2
  refine ⟨2+3*(v/165),1+2*(v/M),by omega,⟨v/M,by omega⟩,?_⟩
  change 55*(2+3*(v/165))=2+D*(1+2*(v/M))
  nlinarith only [e1,e2]

theorem dyadic_transfer_iff (s : ℕ) :
    (Good (2*4^s) → Good (9*(2*4^s)+2)) ↔ Good (3^(s+1)) := by
  have h := even_index_odd_exponent s 1 (by decide)
  simp only [Nat.mul_one] at h
  have eq : 2*4^s=2^(2*s+1)*1 := by rw [pow_succ,pow_mul]; ring
  have low : Good (2*4^s) := eq ▸ (strip_two (2*s+1) 1).mpr good_one
  exact ⟨fun f => h.mp (f low),fun g _ => h.mpr g⟩

private theorem all_even (k w : ℕ) : landing k (2^k*w)=w := by
  induction k with
  | zero => simp [landing]
  | succ k ih =>
    rw [show 2^(k+1)*w=2*(2^k*w) by rw [pow_succ]; ring,landing]
    simpa [shortcut] using ih

private theorem all_odd (k w : ℕ) (hw : 0<w) :
    landing k (2^k*w-1)=3^k*w-1 := by
  induction k generalizing w with
  | zero => simp [landing]
  | succ k ih =>
    have hpos : 0<2^k*w := by positivity
    have h : shortcut (2*(2^k*w)-1)=3*(2^k*w)-1 := by
      rw [shortcut,if_neg (by omega)]; omega
    rw [show 2^(k+1)*w=2*(2^k*w) by rw [pow_succ]; ring,landing,h,
      show 3*(2^k*w)=2^k*(3*w) by ring,ih _ (by omega),pow_succ]; ring

/-- When an odd start has a short first accelerated step, the duration of
that step is exactly the length of the upper start's initial odd run. -/
theorem odd_block {k a z : ℕ} (hz : Odd z) (ha : 0<a)
    (he : 3*z+1=2^(k+1)*a) :
    landing (k+1) z=a ∧ landing (k+1) (9*z+2)=3^(k+2)*a-1 := by
  have h : shortcut z=2^k*a := by
    have hp := Nat.odd_iff.mp hz
    rw [shortcut,if_neg (by omega),he,
      show 2^(k+1)*a=2*(2^k*a) by rw [pow_succ]; ring]
    simp
  have eq : 9*z+2=2^(k+1)*(3*a)-1 := by
    rw [show 2^(k+1)*(3*a)=3*(2^(k+1)*a) by ring,←he]; omega
  constructor
  · rw [landing,h,all_even]
  · rw [eq,all_odd _ _ (by omega),pow_succ 3 (k+1)]; ring

private theorem witness_start_bound (t z : ℕ) (witness : landing t z=1) :
    z=2^t ∨ 3*z+1≤2^t := by
  induction t generalizing z with
  | zero =>
    change z=1 at witness
    exact Or.inl (by simpa using witness)
  | succ t ih =>
    change landing t (shortcut z)=1 at witness
    have h := ih _ witness
    rw [pow_succ]
    by_cases he : z%2=0
    · simp only [shortcut,if_pos he] at h
      omega
    · simp only [shortcut,if_neg he] at h
      have ho : z%2=1 := by omega
      omega

private theorem upper (t y : ℕ) :
    2^t*(landing t y+1) ≤ 3^t*(y+1) := by
  induction t generalizing y with
  | zero => simp [landing]
  | succ t ih =>
    have step : 2*(shortcut y+1) ≤ 3*(y+1) := by
      unfold shortcut
      split <;> omega
    rw [landing,pow_succ 2 t,pow_succ 3 t]
    nlinarith only [Nat.mul_le_mul_left 2 (ih (shortcut y)),
      Nat.mul_le_mul_left (3^t) step]

private theorem pure_strict (k : ℕ) :
    landing (k+3) (9*2^(k+3)+2)+1 < 3^((k+3)+1) := by
  have path := landing_cylinder 3 2 (9*2^k)
  have hc : landing 3 2=1 ∧ oddCount 3 2=1 := by decide
  rw [hc.1,hc.2] at path
  have pref : landing 3 (9*2^(k+3)+2)=27*2^k+1 := by
    rw [show 9*2^(k+3)+2=2+2^3*(9*2^k) by rw [pow_add]; ring,path]; ring
  have bound := upper k (27*2^k+1)
  have pos2 : 0<2^k := by positivity
  have pos3 : 0<3^k := by positivity
  have small : 27*2^k+1+1 < 81*2^k := by omega
  have h := lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_left small pos3)
  have scaled : 2^k*(landing k (27*2^k+1)+1) < 2^k*3^((k+3)+1) := by
    calc
      _ < 3^k*(81*2^k) := h
      _ = _ := by rw [show k+3+1=k+4 by omega,pow_add 3 k 4]; ring
  nth_rw 1 [Nat.add_comm k 3]
  rw [landing_add,pref]
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- Sharp over all starts with a witness at time t, for t at least three.
Equality means that the lower start takes one odd step followed by halvings. -/
theorem upper_at_witness {t z : ℕ} (ht : 3≤t) (low : landing t z=1) :
    landing t (9*z+2)+1 ≤ 3^(t+1) ∧
    (landing t (9*z+2)+1 = 3^(t+1) ↔ 3*z+1 = 2^t) := by
  rcases witness_start_bound t z low with pure | small
  · obtain ⟨k,hk⟩ : ∃ k, t=k+3 := ⟨t-3,by omega⟩
    subst t
    subst z
    have h := pure_strict k
    have p : 0<2^(k+3) := by positivity
    exact ⟨h.le, ⟨fun he => (h.ne he).elim, fun he => by omega⟩⟩
  have bound := upper t (9*z+2)
  have pos : 0<2^t := by positivity
  have norm : 3^t*(3*2^t)=2^t*3^(t+1) := by rw [pow_succ]; ring
  have top : 2^t*(landing t (9*z+2)+1) ≤ 2^t*3^(t+1) := calc
    _ ≤ _ := bound
    _ ≤ 3^t*(3*2^t) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := norm
  refine ⟨Nat.le_of_mul_le_mul_left top pos, ?_⟩
  constructor
  · intro hit
    by_contra! hne
    have gap : 9*z+2+1<3*2^t := by omega
    have lt := lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_left gap (by positivity))
    rw [hit,norm] at lt
    omega
  · intro h
    have eq : 9*z+2=2^t*3-1 := by omega
    rw [eq,all_odd _ _ (by decide),pow_succ 3 t]
    have hpos : 0<3^t := by positivity
    omega

theorem extremal_family (j : ℕ) :
    ∃ z, z%3=2 ∧ 3*z+1=2^(6*j+4) ∧ landing (6*j+4) z=1 ∧
      landing (6*j+4) (9*z+2)=3^(6*j+5)-1 := by
  let t := 6*j+4
  let z := (2^t-1)/3
  have he : 2^t=16*(2^6)^j := by dsimp only [t]; rw [pow_add,pow_mul]; ring
  have hr : 2^t%9=7 := by
    have h := Nat.ModEq.mul_left 16 (Nat.ModEq.pow j (by decide : 2^6 ≡ 1 [MOD 9]))
    simpa [Nat.ModEq,he] using h
  have hZ : z%3=2 ∧ 3*z+1=2^t := by dsimp [z]; omega
  have h2 : 2^t%2=0 := by rw [he]; omega
  have hz : Odd z := Nat.odd_iff.mpr (by omega)
  have pair := odd_block (k:=6*j+3) (a:=1) hz (by decide) (by simpa [t] using hZ.2)
  exact ⟨z,hZ.1,hZ.2,pair.1,by simpa using pair.2⟩

theorem extremal_first {t z r : ℕ} (ht : 3≤t) (hz : Odd z) (eq : 3*z+1=2^t)
    (witness : landing r z=1) : t≤r := by
  by_contra! hr
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) hr
  rcases witness_start_bound r z witness with h | h
  · cases r with
    | zero =>
      have eight : 8≤2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
      norm_num at h
      omega
    | succ r =>
      obtain ⟨a,ha⟩ := hz
      rw [pow_succ] at h
      omega
  · omega

/-- A new certificate appending d steps at the end of the lower witness
necessarily pays this cost on the extremal family. -/
theorem remaining_length {t z d : ℕ} (family : landing t (9*z+2)=3^(t+1)-1)
    (hit : landing (t+d) (9*z+2)=1) : 3^(t+1)-1 ≤ 2^d := by
  rw [landing_add,family] at hit
  rcases witness_start_bound _ _ hit with h | h <;> omega

end CollatzTransfer
