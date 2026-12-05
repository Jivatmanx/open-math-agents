import CollatzPostRise

/-! An explicit family defeats every fixed pair of independent clocks for
the adjacent normalized Mersenne states V and 9V+1. -/
namespace CollatzPostRiseClocks
open CollatzStrongInduction CollatzExactDepth

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem cycle (t : ℕ) :
    (landing t 1=1 ∧ landing t 2=2) ∨ (landing t 1=2 ∧ landing t 2=1) := by
  induction t with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ t ih =>
    change (landing t 2=1 ∧ landing t 1=2) ∨ (landing t 2=2 ∧ landing t 1=1)
    rcases ih with h|h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩

private theorem anchors (t : ℕ) :
    landing t 10<16 ∧ landing t 1<16 ∧ landing t 10≠landing t 1 := by
  by_cases h : t<4
  · interval_cases t <;> decide
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤t by omega)
    rw [(clocks 4 i 10).1,(clocks 4 i 1).1]
    change landing i 2<16 ∧ landing i 1<16 ∧ landing i 2≠landing i 1
    rcases cycle i with h|h <;> rw [h.1,h.2] <;> decide

private theorem lifted_prefix (s a x k w : ℕ) (fit : a≤s) :
    landing a (x+2^(s+4)*(k*w)) =
      landing a x+16*(w*(2^(s-a)*(k*3^(oddCount a x)))) := by
  have split : 2^(s+4)=2^a*(2^(s-a)*16) := by
    rw [←Nat.mul_assoc,←pow_add,show a+(s-a)=s by omega,pow_add 2 s 4]
    rfl
  rw [split,Nat.mul_assoc (2^a),landing_cylinder]
  ring

private theorem exponent_unique (u v a b : ℕ) (uo : u%2=1) (vo : v%2=1)
    (eq : 2^a*u=2^b*v) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [pow_zero,Nat.one_mul,show 2^(b+1)*v=2*(2^b*v) by rw [pow_succ]; ring] at eq
      omega
  | succ a ih =>
    rw [show 2^(a+1)*u=2*(2^a*u) by rw [pow_succ]; ring] at eq
    cases b with
    | zero => rw [pow_zero,Nat.one_mul] at eq; omega
    | succ b =>
      rw [show 2^(b+1)*v=2*(2^b*v) by rw [pow_succ]; ring] at eq
      exact congrArg Nat.succ (ih b (by omega))

/-- Unequal clocks cannot repair this binary cylinder. -/
theorem missed_window (s w a b : ℕ) (wp : 0<w) (ha : a≤s) (hb : b≤s) :
    landing a (9*(1+2^(s+4)*w)+1)≠landing b (1+2^(s+4)*w) := by
  have hi := lifted_prefix s a 10 9 w ha
  have lo := lifted_prefix s b 1 1 w hb
  simp only [Nat.one_mul] at lo
  rw [show 9*(1+2^(s+4)*w)+1=10+2^(s+4)*(9*w) by ring,hi,lo]
  intro eq
  have up := (anchors a).1
  have down := (anchors b).2.1
  have same : landing a 10=landing b 1 := by omega
  rw [same] at eq
  have coeff : 2^(s-a)*(9*3^(oddCount a 10))=2^(s-b)*3^(oddCount b 1) :=
    Nat.eq_of_mul_eq_mul_left wp (by omega)
  have uo := Nat.odd_iff.mp ((by decide : Odd (9:ℕ)).mul ((by decide : Odd (3:ℕ)).pow (n:=oddCount a 10)))
  have vo := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=oddCount b 1))
  have clocksEq := exponent_unique _ _ _ _ uo vo coeff
  have c : a=b := by omega
  subst b
  exact (anchors a).2.2 same

/-- Squaring gains one binary digit while retaining the odd base. -/
theorem square_block (s c m : ℕ) :
    ∃ w : ℕ, (1+2^(c+1)*m)^(2^s)=1+2^(s+c+1)*w := by
  induction s with
  | zero => exact ⟨m,by simp⟩
  | succ s ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨w+2^(s+c)*w^2,?_⟩
    rw [pow_succ 2 s,pow_mul _ (2^s) 2,h,show s+1+c+1=(s+c+1)+1 by omega,
      pow_succ 2 (s+c+1),pow_succ 2 (s+c)]
    ring

theorem multiples (n x D m : ℕ) (h : x=1+D*m) : ∃ w : ℕ, x^n=1+D*w := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hp⟩ := ih
    exact ⟨w+m+D*w*m,by rw [pow_succ,hp,h]; ring⟩

private theorem anchor (s n : ℕ) (pn : 0<n) :
    let H := 2^(s+2)*n
    ∃ w : ℕ, 0<w ∧ (9^(3^H)-1)/8=1+2^(s+4)*w := by
  intro H
  obtain ⟨p,sq⟩ := square_block (s+1) 2 1
  change 9^(2^(s+1))=1+2^(s+4)*p at sq
  have p3 : 3^(2^(s+2))=9^(2^(s+1)) := by
    rw [show 2^(s+2)=2*2^(s+1) by rw [pow_succ 2 (s+1)]; ring,pow_mul]
    rfl
  obtain ⟨v,ev⟩ := multiples n _ _ _ (p3.trans sq)
  have ev' : 3^H=1+2^(s+4)*v := by dsimp only [H]; rw [pow_mul]; exact ev
  obtain ⟨k,h9⟩ := square_block (s+4) 2 1
  change 9^(2^(s+4))=1+2^(s+7)*k at h9
  obtain ⟨w,ew⟩ := multiples v _ _ _ h9
  have image : 9^(3^H)=9+2^(s+7)*(9*w) := by
    rw [ev',pow_add,pow_mul,ew]; ring
  have positive : 0<H := by dsimp only [H]; positivity
  have bnd := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤H by omega)
  have bigger := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) (show 3≤3^H by omega)
  have wp : 0<w := by
    by_contra! z
    have e : w=0 := by omega
    simp [e] at image
    omega
  refine ⟨9*w,by positivity,?_⟩
  have form : 9^(3^H)=1+8*(1+2^(s+4)*(9*w)) := by
    rw [image,show s+7=(s+4)+3 by omega,pow_add 2 (s+4)]; ring
  rw [form,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<8)]

/-- The disjoint prefix cylinders contain actual positive parameters H. -/
theorem prescribed_deadline (s n a b : ℕ) (pn : 0<n) (ha : a≤s) (hb : b≤s) :
    let H := 2^(s+2)*n
    let V := (9^(3^H)-1)/8
    landing a (9*V+1)≠landing b V := by
  intro H V
  obtain ⟨w,wp,rep⟩ := anchor s n pn
  change V=1+2^(s+4)*w at rep
  rw [rep]
  exact missed_window s w a b wp ha hb

end CollatzPostRiseClocks
