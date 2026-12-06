import CollatzFinalMod

namespace CollatzFinalBits
open CollatzFinalSigned CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem nine_square (s : ℕ) :
    ∃ v : ℕ, v%2=1 ∧ 9^(2^s)=1+2^(s+3)*v := by
  induction s with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ s ih =>
    obtain ⟨u,odd,eq⟩ := ih
    refine ⟨u+2^(s+2)*u^2,?_,?_⟩
    · have even : 2^(s+2)%2=0 := by rw [pow_succ];simp
      simp [Nat.add_mod,Nat.mul_mod,odd,even]
    · rw [pow_succ 2 s,pow_mul,eq,
        show 2^(s+1+3)=2*2^(s+3) by rw [show s+1+3=(s+3)+1 by omega,pow_succ];ring,
        show 2^(s+3)=2*2^(s+2) by rw [pow_succ];ring]
      ring

private theorem block (D a n : ℕ) (even : D%2=0) (odd : a%2=1) :
    ∃ w : ℕ, w%2=n%2 ∧ (1+D*a)^n=1+D*w := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨w,par,eq⟩ := ih
    refine ⟨w+a+D*(w*a),?_,?_⟩
    · simp [Nat.add_mod,Nat.mul_mod,even,odd,par]
    · rw [pow_succ,eq];ring

private theorem odd_pow (a n : ℕ) (odd : a%2=1) : a^n%2=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih,odd]

/-- For same-parity exponents this is the exact two-bit valuation gain. -/
theorem difference (s H v : ℕ) (positive : 1≤s) (ov : v%2=1) :
    ∃ u : ℕ, u%2=1 ∧ X (K (H+2^s*v))=X (K H)+2^(s+2)*u := by
  obtain ⟨a,ao,ar⟩ := nine_square (s-1)
  rw [show s-1+3=s+2 by omega] at ar
  have p : 3^(2^s)=1+2^(s+2)*a := by
    rw [show 2^s=2*2^(s-1) by conv_lhs => rw [show s=(s-1)+1 by omega,pow_succ,Nat.mul_comm]]
    rw [pow_mul];exact ar
  have e : 2^(s+2)%2=0 := by rw [pow_succ];simp
  obtain ⟨b,bo,br⟩ := block (2^(s+2)) a v e ao
  rw [ov] at bo
  let l := 3^H*b
  have lo : l%2=1 := by dsimp [l];rw [Nat.mul_mod,odd_pow 3 H (by decide),bo]
  have form : K (H+2^s*v)=K H+2^(s+2)*l := by
    dsimp only [K,l];rw [pow_add,pow_mul,p,br];ring
  obtain ⟨c,co,cr⟩ := nine_square (s+2)
  have even : 2^(s+2+3)%2=0 := by rw [pow_succ];simp
  obtain ⟨w,wo,wr⟩ := block (2^(s+2+3)) c l even co
  rw [lo] at wo
  have prod : 9^(K (H+2^s*v))=9^(K H)+8*(2^(s+2)*(9^(K H)*w)) := by
    rw [form,pow_add,pow_mul,cr,wr,pow_add 2 (s+2) 3];ring
  have x := CollatzFirstCrossing.native_form (K H)
  have y := CollatzFirstCrossing.native_form (K (H+2^s*v))
  refine ⟨9^(K H)*w,?_,?_⟩
  · rw [Nat.mul_mod,odd_pow 9 _ (by decide),wo]
  · omega

end CollatzFinalBits
