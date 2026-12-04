import CollatzLatePowers

/-!
# First passage times for the powers-of-three parity certificate

The clock is assigned zero when no witness exists. This convention is used
only in maxima; validity of a clock always has an explicit existence premise.
-/
namespace CollatzWitnessTimes
open CollatzStrongInduction CollatzPowers CollatzLatePowers

theorem exceptional_witnesses_iff :
    (∀ k, 0<k → Miss k → ∃ t, Pass k t) ↔ ∀ k, Good (3^k) := by
  constructor
  · intro h k
    exact (exceptional_iff k).mpr (fun r _ pos late => h r pos late) k (le_refl _)
  · intro h k _ _
    exact (power_score_iff k).mp (h k)

noncomputable def clock (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, Pass k t then Nat.find h else 0

theorem clock_valid {k : ℕ} (h : ∃ t, Pass k t) : Pass k (clock k) := by
  classical
  simpa only [clock,dif_pos h] using Nat.find_spec h

theorem clock_min {k t : ℕ} (p : Pass k t) : clock k≤t := by
  classical
  have h : ∃ a, Pass k a := ⟨t,p⟩
  simpa only [clock,dif_pos h] using Nat.find_min' h p

private theorem count_add (a b x : ℕ) :
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [oddCount,landing]
  | succ a ih => rw [Nat.succ_add,oddCount,oddCount,landing,ih,Nat.add_assoc]

theorem first_window {j t : ℕ} (h : ∃ u, Pass j u) (et : clock j=t+1) :
    485*(j+oddCount (t+1) (3^j)) ≤ 306*(t+1+17) ∧
    306*(t+1+17) < 485*(j+oddCount (t+1) (3^j))+306 := by
  have now := clock_valid h
  rw [et] at now
  have prev : ¬Pass j t := by
    intro p
    have b := clock_min p
    omega
  have appendOne := count_add t 1 (3^j)
  unfold Pass at now prev
  exact ⟨now,by omega⟩

/-- At a positive first-passage time of j, the earlier score has less
than one odd count of slack. This gives an exact test for reusing its clock. -/
theorem transfer_at_first {j t : ℕ} (h : ∃ u, Pass j u) (et : clock j=t+1) (k : ℕ) :
    Pass k (t+1) ↔ k+oddCount (t+1) (3^k)≤j+oddCount (t+1) (3^j) := by
  obtain ⟨lo,hi⟩ := first_window h et
  unfold Pass
  omega

theorem same_witness_times {k : ℕ} (large : 60≤k) (regular : ¬Miss k) :
    ∃ j<k, ∀ t, Pass k t ↔ Pass j t := by
  have absent := mt (miss_iff_deadline k).mpr regular
  push Not at absent
  obtain ⟨j,hjk,meet⟩ := absent
  let d := k/2
  change landing d (3^k)=landing d (3^j) at meet
  have gap := exponent_gap (le_refl d) (le_refl d) meet
  have dk : d≤k := by dsimp [d]; omega
  have dj : d≤j := by dsimp [d] at *; omega
  have masses := (short_rigidity (le_refl d) (le_refl d) dk dj meet).2
  have cutoff : 30≤d := by dsimp [d]; omega
  refine ⟨j,hjk,?_⟩
  intro t
  unfold Pass
  by_cases after : d≤t
  · have eq : d+(t-d)=t := by omega
    have u := count_add d (t-d) (3^k)
    have v := count_add d (t-d) (3^j)
    rw [eq,meet] at u
    rw [eq] at v
    omega
  · omega

private theorem same_clock {k j : ℕ} (cover : ∀ t, Pass k t ↔ Pass j t) :
    clock k=clock j := by
  classical
  by_cases existK : ∃t, Pass k t
  · have existJ : ∃t, Pass j t := ⟨clock k,(cover _).mp (clock_valid existK)⟩
    exact le_antisymm (clock_min ((cover _).mpr (clock_valid existJ)))
      (clock_min ((cover _).mp (clock_valid existK)))
  · have noJ : ¬∃t, Pass j t := by
      rintro ⟨t,pt⟩
      exact existK ⟨t,(cover _).mpr pt⟩
    simp only [clock,dif_neg existK,dif_neg noJ]

noncomputable def record : ℕ → ℕ
  | 0 => clock 0
  | n+1 => max (record n) (clock (n+1))

private theorem clock_le_record {j n : ℕ} (hj : j≤n) : clock j≤record n := by
  induction n with
  | zero =>
    have eq : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases eq : j=n+1
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem regular_record {n : ℕ} (large : 60≤n+1) (regular : ¬Miss (n+1)) :
    record (n+1)=record n := by
  obtain ⟨j,hj,h⟩ := same_witness_times large regular
  have v : clock (n+1)≤record n := (same_clock h).le.trans (clock_le_record (by omega))
  exact max_eq_left v

theorem beyond_prior_times {n : ℕ} (large : 60≤n+1)
    (previous : ∀ j≤n, ∃ t, Pass j t)
    (waiting : ∀ t≤record n, ¬Pass (n+1) t) : Miss (n+1) := by
  by_contra regular
  obtain ⟨j,hj,transfer⟩ := same_witness_times large regular
  have earlier : j≤n := by omega
  exact waiting (clock j) (clock_le_record earlier)
    ((transfer _).mpr (clock_valid (previous j earlier)))

/-- Number of exceptional indices in (B,B+n]. Miss has a finite deadline
test; classical choice merely avoids constructing the decision procedure here. -/
noncomputable def misses (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => by classical exact misses B n + if Miss (B+n+1) then 1 else 0

theorem bounded_extensions {B C n : ℕ} (base : 59≤B)
    (budget : ∀ m<n, Miss (B+m+1) → clock (B+m+1)≤record (B+m)+C) :
    record (B+n)≤record B+C*misses B n := by
  classical
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    have prior := ih (fun m hm => budget m (by omega))
    by_cases h : Miss (B+n+1)
    · have cap := budget n (by omega) h
      rw [Nat.add_succ,record,misses,if_pos h,Nat.mul_add,Nat.mul_one]
      exact max_le (by omega) (by omega)
    · rw [Nat.add_succ,regular_record (by omega) h,misses,if_neg h,Nat.add_zero]
      exact prior

theorem budget_necessary {B C n : ℕ} (base : 59≤B) (pass : ∃ t, Pass (B+n) t)
    (budget : ∀ m<n, Miss (B+m+1) → clock (B+m+1)≤record (B+m)+C) :
    485*(B+n)≤306*(record B+17)+306*C*misses B n := by
  have p := clock_valid pass
  unfold Pass at p
  have bound := (clock_le_record (le_refl (B+n))).trans (bounded_extensions base budget)
  rw [Nat.mul_assoc]
  omega

/-- With a zero-density exceptional set and unboundedly many successful
exponents, infinitely many successful exceptions need unbounded extensions
beyond all earlier finite witness times. -/
theorem exceptional_record_jump (B C : ℕ) (base : 59≤B)
    (unbounded : ∀ M, ∃ k≥M, ∃ t, Pass k t)
    (sparse : ∀ D, ∃ M, ∀ n≥M, D*misses B n≤n) :
    ∃ m, Miss (B+m+1) ∧ (∃ t, Pass (B+m+1) t) ∧
      record (B+m)+C < clock (B+m+1) := by
  classical
  by_contra! small
  obtain ⟨M,thin⟩ := sparse (306*C)
  obtain ⟨k,large,hk⟩ := unbounded (B+M+306*(record B+17)+1)
  let n := k-B
  have eq : B+n=k := by dsimp [n]; omega
  have amount := thin n (by dsimp [n]; omega)
  have h := budget_necessary (B:=B) (C:=C) (n:=n) base (eq ▸ hk) (by
    intro m _ hm
    by_cases ok : ∃ t, Pass (B+m+1) t
    · exact small m hm ok
    · simp [clock,dif_neg ok])
  dsimp only [n] at *
  omega

end CollatzWitnessTimes
