import CollatzScoreVisitors

/-! Kernel replays of the yes, no, and genuine record examples. -/
namespace CollatzScoreExamples
open CollatzStrongInduction CollatzLatePowers CollatzTriplingCertificate
open CollatzNormalizedCatalogue CollatzBalancedDeadline CollatzScoreVisitors

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private def firstFlag : ℕ → ℕ → Bool
  | 0,x => decide (x=1)
  | t+1,x => if x=1 then false else firstFlag t (shortcut x)

private theorem flag_sound (u x : ℕ) (ok : firstFlag u x=true) : FirstHit x u := by
  induction u generalizing x with
  | zero =>
    have eq : x=1 := of_decide_eq_true ok
    exact ⟨eq,fun _ h => by omega⟩
  | succ u ih =>
    by_cases eq : x=1
    · simp [firstFlag,eq] at ok
    · rw [firstFlag,if_neg eq] at ok
      have rest := ih _ ok
      refine ⟨rest.1,?_⟩
      intro s le
      cases s with
      | zero => exact eq
      | succ s => exact rest.2 s (by omega)

private def data : List (ℕ × ℕ) := [
  (0,0),(5,1),(59,33),(21,7),(29,10),(86,44),(86,42),(67,28),(124,62),
  (94,41),(170,87),(273,150),(254,136),(216,110),(254,132),(254,130),
  (300,157),(300,155),(300,153),(300,151),(300,149),(330,166),(330,164),
  (330,162),(330,160),(330,158),(487,255),(330,154)]

private def row (j : ℕ) := data.getD (j-1) (0,0)
private def rowScore (j : ℕ) : ℤ := 4*(j:ℤ)+2*((row j).2:ℤ)-((row j).1:ℤ)

private theorem replay : ∀ i : Fin 28,
    let j := i.val+1
    firstFlag (row j).1 (X j)=true ∧ oddCount (row j).1 (X j)=(row j).2 := by decide +kernel

private theorem row_ok (j : ℕ) (pos : 1≤j) (le : j≤28) :
    FirstHit (X j) (row j).1 ∧ score (4*j) (X j) (row j).1=rowScore j := by
  let i : Fin 28 := ⟨j-1,by omega⟩
  have r := replay i
  dsimp only at r
  rw [show i.val+1=j by dsimp only [i]; omega] at r
  refine ⟨flag_sound _ _ r.1,?_⟩
  dsimp only [score,rowScore]; rw [r.2]; omega

private theorem two_keys : ∀ i : Fin 9, rowScore (i.val+1)≠28 ∧ rowScore (i.val+1)≤36 := by decide
private theorem three_cap : ∀ i : Fin 27, rowScore (i.val+1)≤131 := by decide
private theorem record_cap : ∀ i : Fin 21, rowScore (i.val+1)≤82 := by decide

theorem no_ten : FirstHit (X 10) 94 ∧ score 40 (X 10) 94=28 ∧
    (∀ j, 1≤j → j<10 → ¬Balanced 10 j (X 10) (X j)) ∧
    score 36 (X 9) 124=36 := by
  obtain ⟨first,sc⟩ := row_ok 10 (by decide) (by decide)
  have eq : score 40 (X 10) 94=28 := sc
  refine ⟨first,eq,?_,(row_ok 9 (by decide) (by decide)).2⟩
  intro j pos small meet
  obtain ⟨low,ls⟩ := row_ok j pos (by omega)
  have same := (balanced_hits 10 j _ _ 94 _ first.1 low.1).mp meet
  change score 40 (X 10) 94=_ at same
  let i : Fin 9 := ⟨j-1,by omega⟩
  have diff := (two_keys i).1
  rw [show i.val+1=j by dsimp only [i]; omega] at diff
  omega

theorem yes_twenty_eight :
    FirstHit (X 28) 330 ∧ score 112 (X 28) 330=90 ∧ score 100 (X 25) 330=90 ∧
    score 108 (X 27) 487=131 ∧ Balanced 28 25 (X 28) (X 25) := by
  refine ⟨(row_ok 28 (by decide) (by decide)).1,(row_ok 28 (by decide) (by decide)).2,
    (row_ok 25 (by decide) (by decide)).2,(row_ok 27 (by decide) (by decide)).2,29,?_⟩
  decide +kernel

theorem score_maxima :
    (∀ j, 1≤j → j<10 → score (4*j) (X j) (row j).1≤36) ∧
    (∀ j, 1≤j → j<28 → score (4*j) (X j) (row j).1≤131) ∧
    (∀ j, 1≤j → j<22 → score (4*j) (X j) (row j).1≤82) ∧
    (∃ j, 1≤j ∧ j<22 ∧ score (4*j) (X j) (row j).1=82) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j pos small
    rw [(row_ok j pos (by omega)).2]
    let i : Fin 9 := ⟨j-1,by omega⟩
    have h := (two_keys i).2
    rwa [show i.val+1=j by dsimp only [i]; omega] at h
  · intro j pos small
    rw [(row_ok j pos (by omega)).2]
    let i : Fin 27 := ⟨j-1,by omega⟩
    have h := three_cap i
    rwa [show i.val+1=j by dsimp only [i]; omega] at h
  · intro j pos small
    rw [(row_ok j pos (by omega)).2]
    let i : Fin 21 := ⟨j-1,by omega⟩
    have h := record_cap i
    rwa [show i.val+1=j by dsimp only [i]; omega] at h
  · exact ⟨21,by decide,by decide,(row_ok 21 (by decide) (by decide)).2⟩

/-- A genuine record in the wider normalized sequence. Here K=22 is an
earlier catalogue member for H=3, not itself of the form 3^H+1. -/
theorem crossing_example :
    (∀ t<281, ¬Cross 88 82 t (X 22)) ∧ Cross 88 82 281 (X 22) ∧
    landing 281 (X 22)=434153 ∧ oddCount 281 (X 22)=147 ∧
    landing 17 (3*6322811335)=434153 ∧
    6322811335%6=1 ∧ 128*6322811335<(4^22-1)/3 := by
  have neg : ¬Cross 88 82 280 (X 22) := by unfold Cross; decide +kernel
  refine ⟨?_,by unfold Cross; decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
  intro t le cross
  have carry := cross_persists 88 82 t (280-t) (X 22) (by decide) cross
  rw [show t+(280-t)=280 by omega] at carry
  exact neg carry

theorem ordinary_ten :
    landing 57 (X 10)=7688 ∧ landing 42 (3*1477)=7688 ∧
    1477%6=1 ∧ 128*1477<(4^10-1)/3 ∧ (4^10-1)/3≤128*7688 := by decide +kernel

end CollatzScoreExamples
