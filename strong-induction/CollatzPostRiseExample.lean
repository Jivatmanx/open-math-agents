import CollatzPostRiseSources
import CollatzPostRiseClocks

/-! An exact post-rise contact on the offered-source class through H=150. -/
namespace CollatzPostRiseExample
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzPostRiseSources
open CollatzTriplingCertificate

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

private def modNine : ℕ → ℕ → ℕ → ℕ
  | 0,_,m => 1%m
  | s+1,n,m => ((modNine s (n/2) m)^2*9^(n%2))%m

private theorem modNine_ok (s n m : ℕ) (bound : n<2^s) :
    9^n ≡ modNine s n m [MOD m] := by
  induction s generalizing n with
  | zero =>
    have e : n=0 := by simpa using bound
    simp [e,modNine,Nat.ModEq]
  | succ s ih =>
    have short : n/2<2^s := by rw [pow_succ] at bound; omega
    have rep : 9^n=(9^(n/2))^2*9^(n%2) := by rw [←pow_mul,←pow_add]; congr 1; omega
    change 9^n%m=(((modNine s (n/2) m)^2*9^(n%2))%m)%m
    rw [Nat.mod_mod,rep]
    exact ((ih (n/2) short).pow 2).mul_right (9^(n%2))

private def stats : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,p => (x,p)
  | t+1,x,p => stats t (shortcut x) (p+x%2)

private theorem stats_ok (t x p : ℕ) :
    stats t x p=(landing t x,p+oddCount t x) := by
  induction t generalizing x p with
  | zero => simp [stats,landing,oddCount]
  | succ t ih => simp [stats,landing,oddCount,ih,Nat.add_assoc]

private def K0 : ℕ := 3^150-105
private def B : ℕ := 2^11317
private def R : ℕ := (modNine 238 K0 (8*B)-1)/8
private def translate (x : ℕ) := 9^106*x+(9^106-1)/8

private theorem seed_power : modNine 238 K0 (8*B)=1+8*R ∧ R<B := by decide +kernel

private theorem finite_check :
    let lo := stats 11317 R 0
    let hi := stats 11317 (translate R) 0
    hi.1=lo.1 ∧ hi.2=5601 ∧ lo.2=5813 := by decide +kernel

def native (j : ℕ) := (9^j-1)/8

private theorem native_form (j : ℕ) : 9^j=8*native j+1 := by
  have r := (by decide : 9 ≡ 1 [MOD 8]).pow j
  change 9^j%8=1^j%8 at r
  rw [one_pow] at r
  change 9^j%8=1 at r
  let w := 9^j/8
  have split := Nat.mod_add_div (9^j) 8
  rw [r] at split
  change 1+8*w=9^j at split
  dsimp only [native]; rw [←split]; omega

private theorem native_shift (k : ℕ) : native (k+106)=translate (native k) := by
  have h := native_form (k+106)
  rw [pow_add,native_form k] at h
  have stride := native_form 106
  change 9^106=8*((9^106-1)/8)+1 at stride
  dsimp only [translate]
  nlinarith only [h,stride]

private theorem class_mod (s h n c : ℕ) (fit : c≤3^h) :
    9^(3^(h+2^(s+2)*n)-c) ≡ 9^(3^h-c) [MOD 8*2^(s+4)] := by
  let b := 2^(s+4)
  obtain ⟨z,period⟩ := CollatzPostRiseClocks.square_block (s+1) 2 1
  change 9^(2^(s+1))=1+b*z at period
  have p3 : 3^(2^(s+2))=9^(2^(s+1)) := by
    rw [show 2^(s+2)=2*2^(s+1) by rw [pow_succ 2 (s+1)]; ring,pow_mul]; rfl
  obtain ⟨v,ev⟩ := CollatzPostRiseClocks.multiples n _ _ _ (p3.trans period)
  have ix : 3^(h+2^(s+2)*n)-c=3^h-c+b*(3^h*v) := by
    rw [pow_add 3 h,pow_mul 3 (2^(s+2)),ev,Nat.mul_add,Nat.mul_one,
      show 3^h*(b*v)=b*(3^h*v) by ring]
    omega
  obtain ⟨j,per⟩ := CollatzPostRiseClocks.square_block (s+4) 2 1
  change 9^b=1+2^(s+7)*j at per
  have factor : 2^(s+7)=8*b := by
    dsimp only [b]; rw [show s+7=(s+4)+3 by omega,pow_add 2 (s+4)]; ring
  rw [factor] at per
  obtain ⟨a,pa⟩ := CollatzPostRiseClocks.multiples (3^h*v) _ _ _ per
  change _ ≡ _ [MOD 8*b]
  rw [ix,pow_add 9 (3^h-c),pow_mul 9 b,pa,
    show 9^(3^h-c)*(1+8*b*a)=9^(3^h-c)+(8*b)*(9^(3^h-c)*a) by ring]
  simp [Nat.ModEq]

private theorem decomposition (k r b : ℕ) (small : r<b)
    (modu : 9^k ≡ 1+8*r [MOD 8*b]) : ∃ w, native k=r+b*w := by
  change 9^k%(8*b)=(1+8*r)%(8*b) at modu
  rw [Nat.mod_eq_of_lt (show 1+8*r<8*b by omega)] at modu
  let w := 9^k/(8*b)
  have sum := Nat.mod_add_div (9^k) (8*b)
  rw [modu] at sum
  change 1+8*r+8*b*w=9^k at sum
  refine ⟨w,?_⟩
  have shape : 9^k=1+8*(r+b*w) := by nlinarith only [sum]
  dsimp only [native]; rw [shape,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<8)]

private theorem parameter_from_modular_check (s h n c bits r : ℕ) (fit : c≤3^h)
    (bound : 3^h-c<2^bits) (small : r<2^(s+4))
    (checked : modNine bits (3^h-c) (8*2^(s+4))=1+8*r) :
    ∃ w, native (3^(h+2^(s+2)*n)-c)=r+2^(s+4)*w := by
  apply decomposition _ _ _ small
  have m : modNine bits (3^h-c) (8*2^(s+4)) ≡ 1+8*r [MOD 8*2^(s+4)] :=
    congrArg (fun z : ℕ => z%(8*2^(s+4))) checked
  exact (class_mod s h n c fit).trans ((modNine_ok bits (3^h-c) _ bound).trans m)

private theorem parameter (n : ℕ) :
    let H := 150+2^11315*n
    let K := 3^H-105
    ∃ w : ℕ, native K=R+B*w := by
  exact parameter_from_modular_check 11313 150 n 105 238 R
    (by decide) (by decide +kernel) seed_power.2 seed_power.1

/-- All members of the H=150 lift have a genuine later meeting. -/
theorem class_contact (n : ℕ) :
    let H := 150+2^11315*n
    let K := 3^H-105
    landing 11317 (native (K+106))=landing 11317 (native K) := by
  intro H K
  obtain ⟨w,rep⟩ := parameter n
  change native K=R+B*w at rep
  have chk := finite_check
  dsimp only at chk
  simp only [stats_ok,Nat.zero_add] at chk
  have upper : native (K+106)=translate R+B*(9^106*w) := by
    rw [native_shift,rep]; dsimp only [translate]; ring
  have mul : 3^5601*9^106=3^5813 := by
    rw [show (9:ℕ)^106=3^(2*106) by rw [pow_mul]; rfl,←pow_add]
  rw [upper,rep]
  change landing 11317 (translate R+2^11317*(9^106*w))=landing 11317 (R+2^11317*w)
  rw [landing_cylinder,landing_cylinder,chk.1,chk.2.1,chk.2.2,←Nat.mul_assoc,mul]

private theorem normal_arrival (j : ℕ) : landing (2*j+3) (mers (2*j))=native j := by
  rw [(clocks (2*j) 3 _).1]
  have up := (CollatzMersenneShadow.climb (2*j) 1 (by decide)).1
  simp only [Nat.mul_one] at up
  dsimp only [mers]
  rw [up,pow_mul,show (3:ℕ)^2=9 by decide,native_form j,show 8*native j+1-1=8*native j by omega]
  simp only [landing,shortcut]; split_ifs <;> omega

/-- The actual offered state has clock e+11318, and the target clock e+11320. -/
theorem offered_contact (n : ℕ) :
    let H := 150+2^11315*n
    let e := E H
    Prior (Q H) → ∃ d : ℕ, 78≤d ∧ d≤83 ∧ (H+1+d)%6=4 ∧
      2^(H+1+d)≤12*3^H ∧ Good (3^(H+1+d)*U H-1) ∧
      landing (e+11320) (mers e)=landing (e+11318) (3^(H+1+d)*U H-1) := by
  intro H e prior
  have large : 138≤H := by dsimp only [H]; omega
  obtain ⟨d,dl,dh,modu,size,good,hit⟩ := offered_bridge H large prior
  refine ⟨d,dl,dh,modu,size,good,?_⟩
  let K := 3^H-105
  let y := 3^(H+1+d)*U H-1
  have p := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 6≤H by omega)
  have ex : e=2*(K+106) := by dsimp only [e,E,K]; omega
  have low : e-212=2*K := by omega
  have sizeE : 571≤e := by dsimp only [e,E]; omega
  have nh : landing (e+3) (mers e)=native (K+106) := by rw [ex]; exact normal_arrival _
  have nl : landing (e-209) (mers (e-212))=native K := by
    rw [low,show e-209=2*K+3 by omega]; exact normal_arrival _
  change landing 569 y=landing 359 (mers (e-212)) at hit
  have ylow : landing (e+1) y=native K := calc
    _ = landing (e-568) (landing 569 y) := by
      rw [show e+1=569+(e-568) by omega]; exact (clocks _ _ _).1
    _ = landing (e-568) (landing 359 (mers (e-212))) := congrArg (landing _) hit
    _ = landing (e-209) (mers (e-212)) := by
      rw [show e-209=359+(e-568) by omega]; exact (clocks _ _ _).1.symm
    _ = _ := nl
  have c := class_contact n
  change landing 11317 (native (K+106))=landing 11317 (native K) at c
  calc
    _ = landing 11317 (landing (e+3) (mers e)) := (clocks (e+3) 11317 _).1
    _ = landing 11317 (landing (e+1) y) := by rw [nh,ylow]; exact c
    _ = _ := (clocks (e+1) 11317 _).1.symm

theorem class_good (n : ℕ) :
    let H := 150+2^11315*n
    Prior (Q H) → Good (mers (E H)) := by
  intro H prior
  obtain ⟨d,_,_,_,_,good,hit⟩ := offered_contact n prior
  apply (landing_good (E H+11320) _).mpr
  rw [hit]
  exact (landing_good _ _).mp good

end CollatzPostRiseExample
