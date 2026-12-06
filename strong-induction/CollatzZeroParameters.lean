import CollatzZeroBase

namespace CollatzZeroParameters
open CollatzZero CollatzZeroLicenses CollatzPostRise
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem mod16 (j a v : ℕ) (e : j+1=16*v) (k : j=6561*a) : a%16=15 := by
  rw [k] at e
  have eq : (6561*a+1)%16=0 := by rw [e]; simp
  have t : (6561*a)%16=a%16 := by rw [←Nat.mod_mul_mod]; norm_num
  rw [Nat.add_mod,t] at eq
  have small := Nat.mod_lt a (by decide : 0<16)
  omega

theorem data (H : ℕ) (late : 89≤H) :
    ∃ J a u : ℕ, 2^(h H-2)=J+1 ∧ 3*Q H=4*J+3 ∧
      J=6561*a ∧ a%16=15 ∧ J=9^45*u ∧ 0<u := by
  let w := CollatzPostRise.U H
  let J := 3^(H+1)*w
  let a := 3^(H+1-8)*w
  let u := 3^(H+1-90)*w
  obtain ⟨e,_,odd,q⟩ := unit_spec H (by omega)
  change 2^(h H-2)=1+J at e
  change w%2=1 at odd
  change Q H=4*3^H*w+1 at q
  have wp : 0<w := (show ∀ k:ℕ, k%2=1 → 0<k by omega) w odd
  have je : 2^(h H-2)=J+1 := e.trans (Nat.add_comm _ _)
  have qj : 3*Q H=4*J+3 := by rw [q]; dsimp only [J]; rw [pow_succ]; ring
  have ja : J=6561*a := by
    dsimp only [J,a]
    rw [show (6561:ℕ)=3^8 by decide,←Nat.mul_assoc,←pow_add,
      show 8+(H+1-8)=H+1 by omega]
  have ju : J=9^45*u := by
    dsimp only [J,u]
    rw [show (9:ℕ)^45=3^90 by rw [show 90=2*45 by decide,pow_mul]; rfl,
      ←Nat.mul_assoc,←pow_add,show 90+(H+1-90)=H+1 by omega]
  have hh := family H (by omega)
  have sixteen := power_split (h H) 2 6 (by decide) (by omega)
  change 2^(h H-2)=16*2^(h H-6) at sixteen
  exact ⟨J,a,u,je,qj,ja,mod16 J a _ (je.symm.trans sixteen) ja,ju,by dsimp [u]; positivity⟩

end CollatzZeroParameters
