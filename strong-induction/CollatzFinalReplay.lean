import CollatzFinalInstant

namespace CollatzFinalReplay
open CollatzStrongInduction CollatzNormalizedCatalogue CollatzFinalSigned CollatzFinalLift
open CollatzFinalRows CollatzFinalMod CollatzFinalParent CollatzZeroFinite CollatzCrest
open CollatzPostRise CollatzTriplingCertificate
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem counted (t x p : ℕ) : stats t x p=(landing t x,p+oddCount t x) := by
  induction t generalizing x p with
  | zero => simp [stats,landing,oddCount]
  | succ t ih => simp [stats,landing,oddCount,ih,Nat.add_assoc]

def Certificate (s b d f : ℕ) :=
  let t := s+3
  let M := 2^(s+6)
  let R := mpow 9 f (K b-d) M
  let hi := (9^d*R-1)/8
  let lo := (R-1)/8
  let A := stats t hi 0
  let B := stats t lo 0
  decide (d≤K b ∧ K b-d<2^f ∧ 0<R ∧ R<M ∧ A.1=B.1 ∧ 2*d+A.2=B.2)

theorem certify (H s b d f : ℕ) (tag : H%2^(s+1)=b) (df : d≤K H)
    (ok : Certificate s b d f=true) : BalancedAt (K H) d (s+3) := by
  let t := s+3
  let M := 2^(s+6)
  let R := mpow 9 f (K b-d) M
  let hi := (9^d*R-1)/8
  let lo := (R-1)/8
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ (stats t hi 0).1=(stats t lo 0).1 ∧ _) = true at ok
  simp only [decide_eq_true_eq,counted,zero_add] at ok
  obtain ⟨bf,len,rp,rm,meet,od⟩ := ok
  change 0<R at rp; change R<M at rm
  change 2*d+oddCount t hi=oddCount t lo at od
  have size := Nat.mod_lt H (by positivity : 0<2^(s+1)); rw [tag] at size
  have both := (image s b H tag).trans (image s b b (Nat.mod_eq_of_lt size)).symm
  have pH : 9^(K H)=9^d*9^(K H-d) := by rw [←pow_add,show d+(K H-d)=K H by omega]
  have pb : 9^(K b)=9^d*9^(K b-d) := by rw [←pow_add,show d+(K b-d)=K b by omega]
  rw [pH,pb] at both
  have cop : Nat.gcd M (9^d)=1 :=
    (show Nat.Coprime (2:ℕ) 9 by decide).pow_left _ |>.pow_right _
  have eq := (Nat.ModEq.cancel_left_of_coprime cop both).trans (mpow_correct 9 f (K b-d) M len)
  change 9^(K H-d)%M=R%M at eq
  rw [Nat.mod_eq_of_lt rm] at eq
  let u := 9^(K H-d)/M
  have rep : 9^(K H-d)=R+M*u := by dsimp only [u];rw [←eq,Nat.mod_add_div]
  have MM : M=8*2^t := by dsimp [M,t];rw [show s+6=3+(s+3) by omega,pow_add];rfl
  have ph : 9^(K H)=9^d*R+8*(2^t*(9^d*u)) := by rw [pH,rep,MM];ring
  have pl : 9^(K H-d)=R+8*(2^t*u) := by rw [rep,MM];ring
  have pos : 0<9^d*R := by positivity
  have a : X (K H)=hi+2^t*(9^d*u) := by change (9^(K H)-1)/8=_;rw [ph];dsimp only [hi];omega
  have z : X (K H-d)=lo+2^t*u := by change (9^(K H-d)-1)/8=_;rw [pl];dsimp only [lo];omega
  have scale : 3^(oddCount t hi)*9^d=3^(oddCount t lo) := by
    rw [show (9:ℕ)^d=3^(2*d) by rw [pow_mul];rfl,←pow_add,←od,Nat.add_comm]
  change landing t _=landing t _ ∧ _
  rw [a,z,landing_cylinder,landing_cylinder,meet,CollatzPowers.count_cylinder,CollatzPowers.count_cylinder]
  exact ⟨by rw [←Nat.mul_assoc,scale],od⟩

theorem h25 (H : ℕ) (tag : H%2^504=25) :
    BalancedAt (K H) 14 506 ∧ BalancedAt (K H) 5 506 := by
  have lb := Nat.mod_le H (2^504);rw [tag] at lb
  have size := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) lb
  have fit : 14≤K H := by dsimp [K];norm_num at size;omega
  exact ⟨certify H 503 25 14 41 tag fit (by decide +kernel),
    certify H 503 25 5 41 tag (by omega) (by decide +kernel)⟩

end CollatzFinalReplay
