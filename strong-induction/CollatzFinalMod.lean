import CollatzFinalSigned

namespace CollatzFinalMod
open CollatzFinalSigned CollatzNormalizedCatalogue CollatzPostRiseClocks
set_option autoImplicit false
set_option maxHeartbeats 1800000

def mpow (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,m => 1%m
  | f+1,n,m => ((mpow b f (n/2) m)^2*b^(n%2))%m

theorem mpow_correct (b f n m : ℕ) (size : n<2^f) : b^n ≡ mpow b f n m [MOD m] := by
  induction f generalizing n with
  | zero =>
    have z : n=0 := by simpa using size
    simp [z,mpow,Nat.ModEq]
  | succ f ih =>
    have sm : n/2<2^f := by rw [pow_succ] at size; omega
    have eq : b^n=(b^(n/2))^2*b^(n%2) := by rw [←pow_mul,←pow_add]; congr 1; omega
    change b^n%m=(((mpow b f (n/2) m)^2*b^(n%2))%m)%m
    rw [Nat.mod_mod,eq]
    exact ((ih (n/2) sm).pow 2).mul_right _

private theorem reduceExp (b p D n : ℕ) (period : ∃ x, b^p=1+D*x) :
    b^n ≡ b^(n%p) [MOD D] := by
  obtain ⟨x,eq⟩ := period
  obtain ⟨w,ok⟩ := multiples (n/p) _ _ _ eq
  calc b^n=b^(n%p)*(b^p)^(n/p) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
       _≡b^(n%p) [MOD D] := by
         rw [ok]; change _%D=_
         rw [Nat.mul_add,Nat.mul_one,show b^(n%p)*(D*w)=D*(b^(n%p)*w) by ring]
         simp [Nat.add_mod]

def remK (s b : ℕ) := (mpow 3 (s+2) b (2^(s+3))+1)%(2^(s+3))
def compact (s b : ℕ) := mpow 9 (s+3) (remK s b) (2^(s+6))

theorem image (s b H : ℕ) (tag : H%2^(s+1)=b) :
    9^(K H) ≡ compact s b [MOD 2^(s+6)] := by
  obtain ⟨v,vv⟩ := square_block s 2 1
  change (9:ℕ)^(2^s)=1+2^(s+2+1)*v at vv
  have period : 3^(2^(s+1))=1+2^(s+3)*v := by
    rw [show 2^(s+1)=2*2^s by rw [pow_succ]; ring,pow_mul]; exact vv
  have three := reduceExp 3 (2^(s+1)) (2^(s+3)) H ⟨v,period⟩
  rw [tag] at three
  have sb := Nat.mod_lt H (by positivity : 0<2^(s+1))
  rw [tag] at sb
  have bb : b<2^(s+2) := by rw [show s+2=(s+1)+1 by omega,pow_succ]; omega
  have kt : K H ≡ mpow 3 (s+2) b (2^(s+3))+1 [MOD 2^(s+3)] :=
    (three.trans (mpow_correct 3 _ _ _ bb)).add_right 1
  obtain ⟨w,wp⟩ := square_block (s+3) 2 1
  change 9^(2^(s+3))=1+2^(s+6)*w at wp
  have h9 := reduceExp 9 (2^(s+3)) (2^(s+6)) (K H) ⟨w,wp⟩
  change K H%2^(s+3)=remK s b at kt
  rw [kt] at h9
  exact h9.trans (mpow_correct 9 _ _ _ (Nat.mod_lt _ (by positivity : 0<2^(s+3))))

theorem residue (s b H R : ℕ) (tag : H%2^(s+1)=b) (small : R<2^(s+3))
    (finite : compact s b=8*R+1) : X (K H)%2^(s+3)=R := by
  have eq := image s b H tag
  rw [finite] at eq
  have M : 2^(s+6)=8*2^(s+3) := by rw [show s+6=3+(s+3) by omega,pow_add]; rfl
  rw [M] at eq
  change 9^(K H)%(8*2^(s+3))=(8*R+1)%(8*2^(s+3)) at eq
  rw [Nat.mod_eq_of_lt (show 8*R+1<8*2^(s+3) by omega)] at eq
  have dec := Nat.mod_add_div (9^(K H)) (8*2^(s+3))
  rw [eq] at dec
  let w := 9^(K H)/(8*2^(s+3))
  have nx := CollatzFirstCrossing.native_form (K H)
  have val : X (K H)=R+2^(s+3)*w := by
    change 8*R+1+(8*2^(s+3))*w=9^(K H) at dec
    nlinarith only [dec,nx]
  rw [val]; simpa [Nat.add_mod] using Nat.mod_eq_of_lt small

end CollatzFinalMod
