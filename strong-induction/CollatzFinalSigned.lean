import CollatzZeroAudit

/-! Binary lifts of signed rationals with an odd denominator.  The numerator
is stored over a fixed denominator and may cross zero. -/
namespace CollatzFinalSigned
open CollatzStrongInduction CollatzExactDepth
set_option autoImplicit false
set_option maxHeartbeats 1200000

def bit (c : ℤ) : ℕ := if c%2=0 then 0 else 1
def step (d c : ℤ) : ℤ := if c%2=0 then c/2 else (3*c+d)/2
def atS (d : ℤ) : ℕ → ℤ → ℤ
  | 0,c => c
  | t+1,c => atS d t (step d c)
def count (d : ℤ) : ℕ → ℤ → ℕ
  | 0,_ => 0
  | t+1,c => bit c + count d t (step d c)
def evens (d : ℤ) (t : ℕ) (c : ℤ) := t-count d t c

theorem count_le (d c : ℤ) (t : ℕ) : count d t c≤t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have := ih (step d c)
    simp only [count,bit]; split <;> omega

theorem compose (d c : ℤ) (t s : ℕ) :
    atS d (t+s) c=atS d s (atS d t c) ∧
    count d (t+s) c=count d t c+count d s (atS d t c) := by
  induction t generalizing c with
  | zero => simp [atS,count]
  | succ t ih =>
    obtain ⟨v,p⟩ := ih (step d c)
    rw [Nat.succ_add]; simp only [atS,count,v,p,Nat.add_assoc,and_self]

theorem fixed_neg (d : ℤ) (odd : d%2=1) (t : ℕ) :
    atS d t (-d)= -d ∧ count d t (-d)=t := by
  have op : (-d)%2≠0 := by omega
  have f : step d (-d)= -d := by rw [step,if_neg op]; omega
  induction t with
  | zero => simp [atS,count]
  | succ t ih =>
    constructor
    · change atS d t (step d (-d))= -d; rw [f,ih.1]
    · change bit (-d)+count d t (step d (-d))=t+1
      rw [f,ih.2,bit,if_neg op]; omega

private theorem one (d c : ℤ) (x : ℕ) (w : ℤ) (odd : d%2=1)
    (form : d*(x:ℤ)=c+2*w) :
    d*(shortcut x:ℤ)=step d c+3^(bit c)*w ∧ x%2=bit c := by
  have m := congrArg (fun a : ℤ => a%2) form
  have parity : (x:ℤ)%2=c%2 := by simpa [Int.mul_emod,Int.add_emod,odd] using m
  by_cases ev : c%2=0
  · have xe : x%2=0 := by omega
    have ax : (2:ℤ)*((x/2:ℕ):ℤ)=x := by omega
    have ac : 2*(c/2)=c := by omega
    rw [shortcut,if_pos xe,step,if_pos ev,bit,if_pos ev,pow_zero,one_mul]
    have h : 2*(d*((x/2:ℕ):ℤ))=2*(c/2+w) := by
      calc _=d*(2*((x/2:ℕ):ℤ)) := by ring
           _=c+2*w := by rw [ax,form]
           _=_ := by omega
    exact ⟨by omega,xe⟩
  · have xo : x%2=1 := by omega
    have ax : (2:ℤ)*(((3*x+1)/2:ℕ):ℤ)=3*(x:ℤ)+1 := by omega
    have ac : 2*((3*c+d)/2)=3*c+d := by omega
    rw [shortcut,if_neg (by omega),step,if_neg ev,bit,if_neg ev,pow_one]
    have h : 2*(d*(((3*x+1)/2:ℕ):ℤ))=2*((3*c+d)/2+3*w) := by
      calc _=d*(2*(((3*x+1)/2:ℕ):ℤ)) := by ring
           _=3*(d*(x:ℤ))+d := by rw [ax]; ring
           _=3*(c+2*w)+d := by rw [form]
           _=_ := by omega
    exact ⟨by omega,xo⟩

theorem lift (d c : ℤ) (t x : ℕ) (w : ℤ) (odd : d%2=1)
    (form : d*(x:ℤ)=c+2^t*w) :
    d*(landing t x:ℤ)=atS d t c+3^(count d t c)*w ∧ oddCount t x=count d t c := by
  induction t generalizing x c w with
  | zero => simpa [landing,oddCount,atS,count] using form
  | succ t ih =>
    have f : d*(x:ℤ)=c+2*(2^t*w) := by rw [form,pow_succ]; ring
    obtain ⟨next,p⟩ := one d c x _ odd f
    have s : d*(shortcut x:ℤ)=step d c+2^t*(3^(bit c)*w) := by rw [next]; ring
    obtain ⟨endp,cnt⟩ := ih (step d c) (shortcut x) (3^(bit c)*w) s
    simp only [landing,oddCount,atS,count,cnt,p,pow_add]
    exact ⟨by rw [endp]; ring,True.intro⟩

def K (H : ℕ) := 3^H+1

theorem translate (j d : ℕ) :
    CollatzNormalizedCatalogue.X (j+d)=9^d*CollatzNormalizedCatalogue.X j+
      CollatzNormalizedCatalogue.X d := by
  have a := CollatzFirstCrossing.native_form j
  have b := CollatzFirstCrossing.native_form d
  have h := CollatzFirstCrossing.native_form (j+d)
  rw [pow_add] at h
  nlinarith only [h,b,congrArg (fun z : ℕ => z*9^d) a]

end CollatzFinalSigned
