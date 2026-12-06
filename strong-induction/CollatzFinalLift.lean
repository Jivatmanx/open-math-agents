import CollatzFinalSigned

namespace CollatzFinalLift
open CollatzStrongInduction CollatzExactDepth CollatzNormalizedCatalogue CollatzFinalSigned
set_option autoImplicit false
set_option maxHeartbeats 1800000

def den (d : ℕ) : ℤ := 9^d
def seed (c d : ℕ) : ℤ := -(c:ℤ)-(X d:ℤ)
def Hit (c d t e : ℕ) : Prop :=
  atS (den d) t (seed c d)= -den d ∧ count (den d) t (seed c d)+e=t
instance (c d t e : ℕ) : Decidable (Hit c d t e) := by unfold Hit; infer_instance

theorem den_odd (d : ℕ) : den d%2=1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    change ((9:ℤ)^d*9)%2=1
    change (9:ℤ)^d%2=1 at ih
    rw [Int.mul_emod,ih]; decide

theorem den_pow (d : ℕ) : den d=3^(2*d) := by rw [den,pow_mul]; rfl

theorem family_lift (k d c r w : ℕ) (fit : d≤k) (form : X k+c=2^r*w) :
    den d*(landing r (X (k-d)):ℤ)=atS (den d) r (seed c d)+
      3^(count (den d) r (seed c d))*(w:ℤ) ∧
    oddCount r (X (k-d))=count (den d) r (seed c d) := by
  have x := translate (k-d) d
  rw [Nat.sub_add_cancel fit] at x
  have eq : 9^d*X (k-d)+X d+c=2^r*w := by rw [←x,form]
  have ez := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast at ez
  apply lift _ _ _ _ _ (den_odd d)
  dsimp [den,seed]; linarith only [ez]

theorem persistHit (c d a e r : ℕ) (hit : Hit c d a e) (fit : a≤r) :
    Hit c d r e := by
  obtain ⟨q,s⟩ := hit
  obtain ⟨z,o⟩ := compose (den d) (seed c d) a (r-a)
  rw [q,(fixed_neg _ (den_odd d) _).1,show a+(r-a)=r by omega] at z
  rw [q,(fixed_neg _ (den_odd d) _).2,show a+(r-a)=r by omega] at o
  exact ⟨z,by omega⟩

theorem from_hit (k d c r w a e : ℕ) (dfit : d≤k) (fit : a≤r) (room : e+2*d≤r)
    (hit : Hit c d a e) (form : X k+c=2^r*w) :
    landing r (X (k-d))+1=3^(r-e-2*d)*w ∧ oddCount r (X (k-d))+e=r := by
  obtain ⟨l,p⟩ := family_lift k d c r w dfit form
  obtain ⟨z,n⟩ := persistHit _ _ _ _ _ hit fit
  let ecount := count (den d) r (seed c d)
  change ecount+e=r at n
  change den d*(landing r (X (k-d)):ℤ)=_+3^ecount*(w:ℤ) at l
  have pp : (3:ℤ)^ecount=den d*3^(r-e-2*d) := by
    rw [den_pow,←pow_add,show 2*d+(r-e-2*d)=ecount by omega]
  rw [z,pp] at l
  have eq : den d*((landing r (X (k-d)):ℤ)+1)=den d*(3^(r-e-2*d)*(w:ℤ)) := by
    calc _=den d*(landing r (X (k-d)):ℤ)+den d := by ring
         _=_ := by rw [l]; ring
  have pos : (0:ℤ)<den d := by dsimp [den]; positivity
  have ans := mul_left_cancel₀ (ne_of_gt pos) eq
  refine ⟨?_,by rw [p]; exact n⟩
  exact_mod_cast ans

def BalancedAt (k d t : ℕ) :=
  landing t (X k)=landing t (X (k-d)) ∧
  2*d+oddCount t (X k)=oddCount t (X (k-d))

theorem later {k d a b : ℕ} (fit : a≤b) (good : BalancedAt k d a) : BalancedAt k d b := by
  obtain ⟨x,p⟩ := good
  obtain ⟨l1,c1⟩ := clocks a (b-a) (X k)
  obtain ⟨l2,c2⟩ := clocks a (b-a) (X (k-d))
  rw [x,show a+(b-a)=b by omega] at l1 c1
  rw [show a+(b-a)=b by omega] at l2 c2
  exact ⟨l1.trans l2.symm,by omega⟩

theorem two_steps (u : ℕ) (odd : u%2=1) :
    (landing 2 (3*u-1)=landing 2 (u-1) ∧ oddCount 2 (3*u-1)+1=oddCount 2 (u-1)) ∨
    (landing 2 (3*u-1)=landing 2 (9*u-1) ∧ oddCount 2 (3*u-1)=oddCount 2 (9*u-1)+1) := by
  by_cases r : u%4=3
  · left; simp only [landing,oddCount,shortcut]; split_ifs <;> omega
  · right; simp only [landing,oddCount,shortcut]; split_ifs <;> omega

theorem bracket (k c r w a E : ℕ) (large : 9≤k) (fit : a≤r) (room : E+1≤a)
    (odd : w%2=1) (form : X k+c=2^r*w)
    (tar : Hit c 0 a E) (lo : Hit c 8 a (E-15)) (hi : Hit c 9 a (E-19))
    (Elo : 19≤E) :
    let U := 3^(r-E-1)*w
    (landing r (X (k-8))=U-1 ∧ landing r (X k)=3*U-1 ∧ landing r (X (k-9))=9*U-1) ∧
    (BalancedAt k 8 (r+2) ∨ BalancedAt k 9 (r+2)) := by
  intro U
  obtain ⟨tz,tCount⟩ := from_hit k 0 c r w a E (by omega) fit (by omega) tar form
  simp only [Nat.mul_zero,Nat.sub_zero] at tz tCount
  obtain ⟨lz,loC⟩ := from_hit k 8 c r w a (E-15) (by omega) fit (by omega) lo form
  obtain ⟨hz,hiC⟩ := from_hit k 9 c r w a (E-19) (by omega) fit (by omega) hi form
  have f : 3^(r-E)*w=3*U := by
    calc _=3^((r-E-1)+1)*w := congrArg (fun n : ℕ => 3^n*w) (by omega)
         _=_ := by rw [pow_succ]; dsimp [U]; ring
  have low : landing r (X (k-8))=U-1 := by
    rw [show r-(E-15)-2*8=r-E-1 by omega] at lz; dsimp [U]; omega
  have target : landing r (X k)=3*U-1 := by rw [f] at tz; omega
  have high : landing r (X (k-9))=9*U-1 := by
    rw [show r-(E-19)-2*9=(r-E-1)+2 by omega,pow_add] at hz
    have h : 3^(r-E-1)*3^2*w=9*U := by dsimp [U]; ring
    omega
  have par : U%2=1 := by
    have z := (by decide : (3:ℕ) ≡ 1 [MOD 2]).pow (r-E-1)
    change 3^(r-E-1)%2=1^(r-E-1)%2 at z
    rw [one_pow] at z
    dsimp only [U]; rw [Nat.mul_mod,z,odd]; decide
  have h0 := clocks r 2 (X k)
  have h8 := clocks r 2 (X (k-8))
  have h9 := clocks r 2 (X (k-9))
  rw [target] at h0; rw [low] at h8; rw [high] at h9
  refine ⟨⟨low,target,high⟩,?_⟩
  rcases two_steps U par with a|b
  · exact Or.inl ⟨h0.1.trans (a.1.trans h8.1.symm),by omega⟩
  · exact Or.inr ⟨h0.1.trans (b.1.trans h9.1.symm),by omega⟩

end CollatzFinalLift
