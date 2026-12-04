import CollatzMinusOneWindow
import CollatzMinusOneObstruction

/-! Exits from the signed -5 cylinder at an exact 2-adic depth. -/
namespace CollatzExactDepth
open CollatzStrongInduction CollatzForcedTransfer

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem clocks (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) ∧
    oddCount (a+b) x=oddCount a x+oddCount b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing,oddCount]
  | succ a ih =>
    obtain ⟨h,c⟩ := ih (shortcut x)
    rw [Nat.succ_add]; simp [landing,oddCount,h,c,Nat.add_assoc]

theorem mclocks (a b c : ℕ) :
    magnitudeEnd (a+b) c=magnitudeEnd b (magnitudeEnd a c) ∧
    magnitudeCount (a+b) c=magnitudeCount a c+magnitudeCount b (magnitudeEnd a c) := by
  induction a generalizing c with
  | zero => simp [magnitudeEnd,magnitudeCount]
  | succ a ih =>
    obtain ⟨e,q⟩ := ih (magnitudeStep c)
    rw [Nat.succ_add]; simp [magnitudeEnd,magnitudeCount,e,q,Nat.add_assoc]

private theorem laps (r c : ℕ) (endp : magnitudeEnd 3 c=c) (ods : magnitudeCount 3 c=2) :
    magnitudeEnd (3*r) c=c ∧ magnitudeCount (3*r) c=2*r := by
  induction r with
  | zero => simp [magnitudeEnd,magnitudeCount]
  | succ r ih =>
    obtain ⟨ep,ct⟩ := mclocks 3 (3*r) c
    rw [show 3*(r+1)=3+3*r by omega,ep,ct,endp,ods,ih.1,ih.2]; omega

theorem five_laps (r : ℕ) : magnitudeEnd (3*r) 5=5 ∧ magnitudeCount (3*r) 5=2*r :=
  laps r 5 (by decide) (by decide)

theorem high_prefix (r X u : ℕ) (hx : X+5=2^(3*r)*u) :
    landing (3*r) X+5=9^r*u ∧ oddCount (3*r) X=2*r := by
  obtain ⟨a,b⟩ := complementary _ _ _ _ hx
  rw [(five_laps r).1,(five_laps r).2,pow_mul] at a
  exact ⟨a,b.trans (five_laps r).2⟩

theorem prefixes (r X u : ℕ) (hr : 3≤r) (pos : 0<X) (hx : X+5=2^(3*r)*u) :
    landing (3*r) X=9^r*u-5 ∧ landing (3*r) (81*X-1)=9^r*u-7 ∧
      oddCount (3*r) X=2*r ∧ oddCount (3*r) (81*X-1)=2*r-4 := by
  have rep : (81*X-1)+406=2^(3*r)*(81*u) := by
    calc
      _ = 81*(X+5) := by omega
      _ = _ := by rw [hx]; ring
  have rest := laps (r-3) 7 (by decide) (by decide)
  obtain ⟨ep,ct⟩ := mclocks 9 (3*(r-3)) 406
  have a : magnitudeEnd 9 406=7 := by decide
  have b : magnitudeCount 9 406=2 := by decide
  rw [show 9+3*(r-3)=3*r by omega,a,rest.1] at ep
  rw [show 9+3*(r-3)=3*r by omega,a,b,rest.2] at ct
  obtain ⟨high,hp⟩ := high_prefix r X u hx
  obtain ⟨low,lp⟩ := complementary _ _ _ _ rep
  have scale : 3^(2*(r-3)+2)*81=9^r := by
    change 3^(2*(r-3)+2)*3^4=9^r
    rw [←pow_add,show 2*(r-3)+2+4=2*r by omega,pow_mul]; rfl
  rw [ep,ct,show 2+2*(r-3)=2*(r-3)+2 by omega,←Nat.mul_assoc,scale] at low
  exact ⟨by omega,by omega,hp,by omega⟩

private theorem row (t w s : ℕ) (res : w%2^t=s) (pos : 7≤s)
    (hit : landing t (s-5)=landing t (s-7)) (count : oddCount t (s-5)=oddCount t (s-7)) :
    landing t (w-5)=landing t (w-7) := by
  let z := w/2^t
  have e : w=s+2^t*z := by dsimp [z]; rw [←res,Nat.mod_add_div]
  rw [show w-5=(s-5)+2^t*z by omega,show w-7=(s-7)+2^t*z by omega,
    landing_cylinder,landing_cylinder,hit,count]

theorem positive_rows (r X u : ℕ) (hr : 3≤r) (pos : 0<X) (hx : X+5=2^(3*r)*u) :
    let W := 9^r*u
    (W%16=15 → landing (3*r+4) X=landing (3*r+4) (81*X-1)) ∧
    (W%256=106 → landing (3*r+8) X=landing (3*r+8) (81*X-1)) ∧
    (W%2048=396 → landing (3*r+11) X=landing (3*r+11) (81*X-1)) := by
  dsimp only
  obtain ⟨a,b,_,_⟩ := prefixes r X u hr pos hx
  refine ⟨?_,?_,?_⟩ <;> intro res
  · rw [(clocks _ _ _).1,(clocks (3*r) 4 (81*X-1)).1,a,b]
    exact row 4 _ 15 res (by decide) (by decide) (by decide)
  · rw [(clocks _ _ _).1,(clocks (3*r) 8 (81*X-1)).1,a,b]
    exact row 8 _ 106 res (by decide) (by decide) (by decide)
  · rw [(clocks _ _ _).1,(clocks (3*r) 11 (81*X-1)).1,a,b]
    exact row 11 _ 396 res (by decide) (by decide) (by decide)

private theorem power_bit (n : ℕ) : ∃ u, Odd u ∧ 3^(2^(n+1))=1+2^(n+3)*u := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u+2^(n+2)*u^2,?_,?_⟩
    · obtain ⟨v,hv⟩ := hu
      exact ⟨v+2^(n+1)*u^2,by rw [pow_succ 2 (n+1)]; nlinarith only [hv]⟩
    · rw [pow_succ 2 (n+1),pow_mul 3 (2^(n+1)) 2,he,
        show n+1+3=(n+3)+1 by omega,pow_succ 2 (n+3),pow_succ 2 (n+2)]
      ring

private theorem toggle {x r m u : ℕ} (hu : Odd u) (known : x ≡ r [MOD m]) :
    x ≡ r [MOD 2*m] ∨ x+m*u ≡ r [MOD 2*m] := by
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp known
  by_cases even : v%2=0
  · left; apply Nat.modEq_iff_dvd.mpr; refine ⟨v/2,?_⟩
    push_cast; rw [hv]
    have eq : v=2*(v/2) := by omega
    nlinarith only [congrArg (fun z : ℤ => (m:ℤ)*z) eq]
  · right; apply Nat.modEq_iff_dvd.mpr; refine ⟨(v-u)/2,?_⟩
    push_cast
    have odd : (u:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hu
    have eq : v-(u:ℤ)=2*((v-u)/2) := by omega
    nlinarith only [hv,congrArg (fun z : ℤ => (m:ℤ)*z) eq]

/-- Specify any residue of the odd-weighted quotient at an arbitrarily large exponent. -/
theorem weighted_realize (r b target K weight : ℕ) (hr : 3≤r) (aw : Odd weight) :
    ∃ k≥K, ∃ u, 3^k+5=2^(3*r)*u ∧ weight*u ≡ target [MOD 2^b] := by
  induction b with
  | zero =>
    obtain ⟨k,large,u,id⟩ := CollatzPowers.large_shadow_exponents (3*r-3) K
    rw [show 3*r-3+3=3*r by omega] at id
    exact ⟨k,large,u,id,by change (weight*u)%1=target%1; omega⟩
  | succ b ih =>
    obtain ⟨k,large,u,id,known⟩ := ih
    obtain ⟨v,ov,per⟩ := power_bit (3*r+b-3)
    let p := 2^(3*r+b-3+1)
    change 3^p=1+2^(3*r+b-3+3)*v at per
    rw [show 3*r+b-3+3=3*r+b by omega,pow_add] at per
    let w := 3^k*v
    have ow : Odd (weight*w) := aw.mul (((by decide : Odd (3:ℕ)).pow).mul ov)
    rw [show 2^(b+1)=2*2^b by rw [pow_succ]; ring]
    rcases toggle ow known with yes|yes
    · exact ⟨k,large,u,id,yes⟩
    · refine ⟨k+p,large.trans (Nat.le_add_right k p),u+2^b*w,?_,?_⟩
      · rw [pow_add,per]; dsimp only [w]
        nlinarith only [id]
      · rwa [show weight*(u+2^b*w)=weight*u+2^b*(weight*w) by ring]

theorem realize (r b target K : ℕ) (hr : 3≤r) :
    ∃ k≥K, ∃ u, 3^k+5=2^(3*r)*u ∧ 9^r*u ≡ target [MOD 2^b] :=
  weighted_realize r b target K (9^r) hr ((by decide : Odd (9:ℕ)).pow)

theorem check395 :
    (3^395+5)%1024=512 ∧ (9^3*((3^395+5)/512))%16=15 ∧
      landing 13 (3^395)=landing 13 (3^399-1) := by
  decide +kernel

/-- W=5 mod 128 at r=30 admits a different shift, 16, at clock 97. -/
theorem five_positive (X u : ℕ) (hx : X+5=2^90*u)
    (wres : (9^30*u)%128=5) : landing 97 X=landing 97 (3^16*X-1) := by
  have mmod : 49*u ≡ 5 [MOD 128] :=
    (((by decide : 9^30 ≡ 49 [MOD 128]).mul_right u).symm).trans wres
  have inv := mmod.mul_left 81
  rw [show 81*(49*u)=u+128*(31*u) by ring] at inv
  have md : u%128=21 := by simpa [Nat.ModEq,Nat.add_mod] using inv
  let b := u/128
  have rep : X=25996740824992985772881608699+2^97*b := by
    have div := Nat.mod_add_div u 128
    rw [md] at div
    change 21+128*b=u at div
    have same : X+5=(25996740824992985772881608699+2^97*b)+5 := calc
      X+5=2^90*u := hx
      _ = 2^90*(21+128*b) := congrArg (fun z : ℕ => 2^90*z) div.symm
      _ = (25996740824992985772881608699+2^97*b)+5 := by ring
    exact Nat.add_right_cancel same
  have certified := CollatzMinusOneWindow.lift_pair 97 25996740824992985772881608699
    (3^16) b (by decide) (by decide +kernel) (by decide +kernel)
  exact Eq.mpr (congrArg (fun x : ℕ => landing 97 x=landing 97 (3^16*x-1)) rep) certified

end CollatzExactDepth
