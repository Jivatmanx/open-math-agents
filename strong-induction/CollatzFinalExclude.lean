import CollatzFinalLift

/-! A finite certificate excludes all earlier normalized gaps through r+1.
The absorbing cases in the certificate are a fixed signed state and exhaustion
of the available even departures. -/
namespace CollatzFinalExclude
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue CollatzFinalSigned CollatzFinalLift
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

def Banned (d E : ℕ) (b : ℤ) (e : ℕ) :=
  (b= -den d → e+2*d≠E) ∧ (3*b= -2*den d → e+2*d≠E+1)
instance (d E : ℕ) (b : ℤ) (e : ℕ) : Decidable (Banned d E b e) := by
  unfold Banned; infer_instance

def Stable (d E : ℕ) (b : ℤ) (e : ℕ) :=
  E+1<e+2*d ∨ (b= -den d ∧ e+2*d≠E)
instance (d E : ℕ) (b : ℤ) (e : ℕ) : Decidable (Stable d E b e) := by
  unfold Stable; infer_instance

def check (d E : ℕ) : ℕ → ℤ → ℕ → Bool
  | 0,b,e => decide (Stable d E b e)
  | fuel+1,b,e => decide (Stable d E b e) ||
      (decide (Banned d E b e) && check d E fuel (step (den d) b) (e+(1-bit b)))

private theorem stable_sound (d E : ℕ) (b : ℤ) (e n : ℕ) (stop : Stable d E b e) :
    Banned d E (atS (den d) n b) (e+evens (den d) n b) := by
  rcases stop with high|⟨fixed,wrong⟩
  · constructor <;> intro _ <;> omega
  · subst b
    obtain ⟨v,p⟩ := fixed_neg (den d) (den_odd d) n
    rw [evens,p,v,Nat.sub_self,Nat.add_zero]
    have pos : 0<den d := by dsimp [den]; positivity
    exact ⟨fun _ => wrong,fun bad => False.elim (by omega)⟩

theorem check_sound (d E f : ℕ) (b : ℤ) (e : ℕ) (ok : check d E f b e=true) (n : ℕ) :
    Banned d E (atS (den d) n b) (e+evens (den d) n b) := by
  induction f generalizing b e n with
  | zero => exact stable_sound d E b e n (of_decide_eq_true ok)
  | succ f ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with stop|⟨now,rest⟩
    · exact stable_sound d E b e n stop
    · cases n with
      | zero => simpa [atS,evens,count] using now
      | succ n =>
        have s := ih _ _ rest n
        have small := count_le (den d) (step (den d) b) n
        have bitSmall : bit b≤1 := by unfold bit; split <;> omega
        change Banned d E (atS (den d) n (step (den d) b)) _
        convert s using 1
        unfold evens; simp only [count]; omega

def CheckGap (c E a d : ℕ) :=
  check d E 40 (atS (den d) a (seed c d)) (evens (den d) a (seed c d))

theorem banned_at (c E a d r : ℕ) (fit : a≤r) (ok : CheckGap c E a d=true) :
    Banned d E (atS (den d) r (seed c d)) (evens (den d) r (seed c d)) := by
  have h := check_sound _ _ _ _ _ ok (r-a)
  obtain ⟨v,p⟩ := compose (den d) (seed c d) a (r-a)
  rw [show a+(r-a)=r by omega] at v p
  rw [v]
  have p0 := count_le (den d) (seed c d) a
  have p1 := count_le (den d) (atS (den d) a (seed c d)) (r-a)
  have e : evens (den d) r (seed c d)=
      evens (den d) a (seed c d)+evens (den d) (r-a) (atS (den d) a (seed c d)) := by
    unfold evens; omega
  rwa [e]

private theorem no_endpoint (d E r x y w : ℕ) (s : ℤ) (p : ℕ)
    (even : x%2=0) (tar : x+1=3^(r-E)*w) (room : E≤r) (ple : p≤r)
    (vis : den d*(y:ℤ)=s+3^p*(w:ℤ)) (ban : Banned d E s (r-p))
    (hit : shortcut x=shortcut y) (grade : 2*d+(r-E)+x%2=p+y%2) : False := by
  rw [even,Nat.add_zero] at grade
  rw [shortcut,if_pos even,shortcut] at hit
  have tz : (x:ℤ)+1=3^(r-E)*(w:ℤ) := by exact_mod_cast tar
  by_cases ye : y%2=0
  · rw [if_pos ye] at hit
    have eq : x=y := by omega
    have eg : r-p+2*d=E := by omega
    apply ban.1 _ eg
    have pow : (3:ℤ)^p=den d*3^(r-E) := by
      rw [den_pow,←pow_add]; congr 1; omega
    have lhs : den d*((x:ℤ)+1)=3^p*(w:ℤ) := by rw [tz,pow]; ring
    rw [←eq] at vis
    linarith only [vis,show den d*(x:ℤ)+den d=3^p*(w:ℤ) by simpa only [mul_add,mul_one] using lhs]
  · have yo : y%2=1 := by omega
    rw [if_neg ye] at hit
    have eq : x=3*y+1 := by omega
    have eg : r-p+2*d=E+1 := by omega
    apply ban.2 _ eg
    have pow : (3:ℤ)^(p+1)=den d*3^(r-E) := by rw [den_pow,←pow_add]; congr 1; omega
    have lhs : den d*((x:ℤ)+1)=3^(p+1)*(w:ℤ) := by rw [tz,pow]; ring
    rw [eq] at lhs
    push_cast at lhs
    rw [pow_succ] at lhs
    nlinarith only [vis,lhs]

theorem none_before (k c E a r w d t : ℕ) (dfit : d≤k) (fit : a≤r)
    (room : E≤a) (odd : w%2=1) (form : X k+c=2^r*w) (tar : Hit c 0 a E)
    (ban : Banned d E (atS (den d) r (seed c d)) (evens (den d) r (seed c d)))
    (time : t≤r+1) : ¬BalancedAt k d t := by
  intro early
  obtain ⟨hit,grade⟩ := later time early
  obtain ⟨tx,tp⟩ := from_hit k 0 c r w a E (by omega) fit (by omega) tar form
  simp only [Nat.mul_zero,Nat.sub_zero] at tx tp
  obtain ⟨v,p⟩ := family_lift k d c r w dfit form
  have left := clocks r 1 (X k)
  have right := clocks r 1 (X (k-d))
  rw [left.1,right.1] at hit
  rw [left.2,right.2,p] at grade
  simp only [landing,oddCount,Nat.add_zero] at hit grade
  have parity : (3^(r-E)*w)%2=1 := by
    have z := (by decide : (3:ℕ) ≡ 1 [MOD 2]).pow (r-E)
    change 3^(r-E)%2=1^(r-E)%2 at z
    rw [one_pow] at z; rw [Nat.mul_mod,z,odd]; decide
  apply no_endpoint d E r _ _ w _ _ (by omega : (landing r (X k))%2=0) tx (by omega)
    (count_le _ _ _) v ban hit
  omega

end CollatzFinalExclude
