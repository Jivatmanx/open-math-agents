import CollatzStrongInduction

/-!
# Repeating a two-step neighbor rule before the seven-step meeting

The supplied seed starts at 49 modulo 128. `Pattern` records exactly that
specified sequence of rules. The odd-exponent extension uses an additional
first step from the pair with lower member 2*x+1.
-/
namespace CollatzNeighborClasses
open CollatzStrongInduction

private theorem clock_add (a b x : ℕ) : landing (a+b) x=landing b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add,landing,landing,ih]

theorem seed (a : ℕ) :
    landing 7 (128*a+49)=27*a+11 ∧ landing 7 (128*a+50)=27*a+11 := by
  have l := landing_cylinder 7 49 a
  have r := landing_cylinder 7 50 a
  have lp : landing 7 49=11 ∧ oddCount 7 49=3 := by decide
  have rp : landing 7 50=11 ∧ oddCount 7 50=3 := by decide
  rw [lp.1,lp.2] at l
  rw [rp.1,rp.2] at r
  constructor
  · rw [show 128*a+49=49+2^7*a by ring,l]; ring
  · rw [show 128*a+50=50+2^7*a by ring,r]; ring

theorem two_step (a : ℕ) :
    landing 2 (4*a+1)=3*a+1 ∧ landing 2 (4*a+2)=3*a+2 := by
  have l := landing_cylinder 2 1 a
  have r := landing_cylinder 2 2 a
  have lp : landing 2 1=1 ∧ oddCount 2 1=1 := by decide
  have rp : landing 2 2=2 ∧ oddCount 2 2=1 := by decide
  rw [lp.1,lp.2] at l
  rw [rp.1,rp.2] at r
  constructor
  · rw [show 4*a+1=1+2^2*a by ring,l]; ring
  · rw [show 4*a+2=2+2^2*a by ring,r]; ring

def Pattern : ℕ → ℕ → Prop
  | 0, x => ∃ b, x=128*b+49
  | r+1, x => ∃ a, x=4*a+1 ∧ Pattern r (3*a+1)

theorem pattern_meeting {r x : ℕ} (pattern : Pattern r x) :
    ∃ b, landing (2*r+7) x=27*b+11 ∧ landing (2*r+7) (x+1)=27*b+11 := by
  induction r generalizing x with
  | zero =>
    obtain ⟨b,rfl⟩ := pattern
    exact ⟨b,(seed b).1,(seed b).2⟩
  | succ r ih =>
    obtain ⟨a,rfl,rest⟩ := pattern
    obtain ⟨b,h1,h2⟩ := ih rest
    obtain ⟨l,u⟩ := two_step a
    refine ⟨b,?_⟩
    rw [show 2*(r+1)+7=2+(2*r+7) by omega,clock_add 2 _ (4*a+1),
      clock_add 2 _ (4*a+1+1),l,show 4*a+1+1=4*a+2 by omega,u]
    exact ⟨h1,h2⟩

theorem pattern_affine (r x : ℕ) : Pattern r x ↔
    ∃ a b, x=4^r*a+1 ∧ 3^r*a=128*b+48 := by
  induction r generalizing x with
  | zero =>
    change (∃ b, x=128*b+49) ↔ _
    simp only [pow_zero,Nat.one_mul]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨128*b+48,b,by omega,rfl⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨b,by omega⟩
  | succ r ih =>
    constructor
    · rintro ⟨v,h,rest⟩
      obtain ⟨a,b,s,e⟩ := (ih _).mp rest
      have eq : 3*v=4^r*a := by omega
      have div : 3 ∣ 4^r*a := ⟨v,eq.symm⟩
      have cop : Nat.Coprime 3 (4^r) := (by decide : Nat.Coprime 3 4).pow_right _
      obtain ⟨u,hu⟩ := cop.dvd_of_dvd_mul_left div
      have vv : v=4^r*u := by rw [hu] at eq; nlinarith only [eq]
      refine ⟨u,b,?_,?_⟩
      · rw [h,vv,pow_succ]; ring
      · rw [pow_succ,Nat.mul_assoc,←hu,e]
    · rintro ⟨a,b,h,e⟩
      refine ⟨4^r*a,?_,(ih _).mpr ⟨3*a,b,?_,?_⟩⟩
      · rw [h,pow_succ]; ring
      · ring
      · rw [←Nat.mul_assoc,←pow_succ,e]

def Coordinates (n r x : ℕ) : Prop :=
  ∃ w, x=1+2^(n+4)*w ∧ (3^r*w)%8=3

theorem pattern_coordinates (r x : ℕ) : Pattern r x ↔ Coordinates (2*r) r x := by
  rw [pattern_affine]
  have scale : (2:ℕ)^(2*r+4)=4^r*16 := by rw [pow_add,pow_mul]; rfl
  constructor
  · rintro ⟨a,b,h,e⟩
    have div : 16 ∣ 3^r*a := ⟨8*b+3,by omega⟩
    have cop : Nat.Coprime 16 (3^r) := (by decide : Nat.Coprime 16 3).pow_right _
    obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left div
    have p : 3^r*a=16*(3^r*w) := by rw [hw]; ring
    exact ⟨w,by rw [h,hw,scale]; ring,by omega⟩
  · rintro ⟨w,h,e⟩
    refine ⟨16*w,(3^r*w)/8,?_,?_⟩
    · rw [h,scale]; ring
    · rw [show 3^r*(16*w)=16*(3^r*w) by ring]
      omega

/-- For every m>=2, the odd part of 3^(2^m)-1 is 5 mod 8. -/
private theorem power_unit (n : ℕ) :
    ∃ b : ℕ, 3^(2^(n+2))=1+2^(n+4)*(5+8*b) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+2^n*(5+8*b)^2,?_⟩
    rw [show n+1+2=(n+2)+1 by omega,pow_succ 2 (n+2),pow_mul 3 (2^(n+2)) 2,h,
      show n+1+4=(n+4)+1 by omega,pow_succ 2 (n+4),pow_add 2 n 4]
    ring

private theorem power_expansion (n q : ℕ) :
    ∃ b : ℕ, 3^(2^(n+2)*q)=1+2^(n+4)*(5*q+8*b) := by
  obtain ⟨u,hu⟩ := power_unit n
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+u+2^(n+1)*(5*q+8*b)*(5+8*u),?_⟩
    rw [Nat.mul_succ,pow_add 3 (2^(n+2)*q) _,h,hu,pow_add 2 n 4,pow_succ 2 n]
    ring

private theorem exponent_divisor (n k : ℕ) {w : ℕ} (h : 3^k=1+2^(n+4)*w) :
    2^(n+2) ∣ k := by
  induction n generalizing w with
  | zero =>
    have mod16 : 3^k%16=1 := by rw [h]; change (1+16*w)%16=1; omega
    have per := Nat.ModEq.mul_left (3^(k%4)) ((by decide : 3^4 ≡ 1 [MOD 16]).pow (k/4))
    rw [one_pow,Nat.mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at per
    change 3^k%16=3^(k%4)%16 at per
    rw [mod16] at per
    have split : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    have z : k%4=0 := by
      rcases split with c | c | c | c
      · exact c
      all_goals rw [c] at per; norm_num at per
    exact ⟨k/4,by change k=4*(k/4); omega⟩
  | succ n ih =>
    have old : 3^k=1+2^(n+4)*(2*w) := by
      rw [h,show n+1+4=(n+4)+1 by omega,pow_succ]; ring
    obtain ⟨q,hq⟩ := ih old
    obtain ⟨b,hb⟩ := power_expansion n q
    rw [←hq] at hb
    have pos : 0<2^(n+4) := by positivity
    have eq : 5*q+8*b=2*w := Nat.eq_of_mul_eq_mul_left pos (by omega)
    refine ⟨q/2,?_⟩
    rw [hq,show n+1+2=(n+2)+1 by omega,pow_succ 2 (n+2),
      Nat.mul_assoc (2^(n+2)) 2 (q/2),show 2*(q/2)=q by omega]

def digit (r : ℕ) := if r%2=0 then 7 else 5

private theorem residue_eight (r : ℕ) : 3^r%8=(if r%2=0 then 1 else 3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases e : r%2=0
    · rw [if_pos e,if_neg (show ¬(r+1)%2=0 by omega)]
    · rw [if_neg e,if_pos (show (r+1)%2=0 by omega)]

private theorem coefficient_test (r q b : ℕ) :
    (3^r*(5*q+8*b))%8=3 ↔ q%8=digit r := by
  rw [Nat.mul_mod,residue_eight]
  have reduce : (5*q+8*b)%8=(5*(q%8))%8 := by omega
  rw [reduce]
  unfold digit
  by_cases h : r%2=0 <;> simp only [h,if_true,if_false]
  all_goals
    have small : q%8<8 := Nat.mod_lt _ (by decide)
    generalize q%8=z at small ⊢
    interval_cases z <;> decide

/-- Exponents in the residue class 2^(n+2)*digit(r) modulo 8*2^(n+2). -/
def ExpClass (n r k : ℕ) : Prop := ∃ b : ℕ, k=2^(n+2)*(digit r+8*b)

theorem class_mod (n r k : ℕ) :
    ExpClass n r k ↔ k % (2^(n+5))=2^(n+2)*digit r := by
  let p := 2^(n+2)
  have modulus : 2^(n+5)=8*p := by
    dsimp [p]; rw [show n+5=(n+2)+3 by omega,pow_add]; ring
  have digit_lt : digit r<8 := by unfold digit; split <;> decide
  have pos : 0<p := by dsimp [p]; positivity
  have small : p*digit r<8*p := by
    rw [Nat.mul_comm 8 p]
    exact Nat.mul_lt_mul_of_pos_left digit_lt pos
  rw [modulus]
  change (∃ b, k=p*(digit r+8*b)) ↔ k%(8*p)=p*digit r
  constructor
  · rintro ⟨b,h⟩
    rw [h,show p*(digit r+8*b)=p*digit r+(8*p)*b by ring]
    simp [Nat.mod_eq_of_lt small]
  · intro h
    refine ⟨k/(8*p),?_⟩
    have eq := Nat.mod_add_div k (8*p)
    rw [h] at eq
    calc
      k = _ := eq.symm
      _ = _ := by ring

theorem exponent_class (n r k : ℕ) :
    Coordinates n r (3^k) ↔ ExpClass n r k := by
  constructor
  · rintro ⟨w,h,test⟩
    obtain ⟨q,hq⟩ := exponent_divisor n k h
    obtain ⟨b,he⟩ := power_expansion n q
    rw [←hq] at he
    have pos : 0<2^(n+4) := by positivity
    have eq : w=5*q+8*b := Nat.eq_of_mul_eq_mul_left pos (by omega)
    rw [eq] at test
    have good := (coefficient_test r q b).mp test
    exact ⟨q/8,by rw [hq,show digit r+8*(q/8)=q by omega]⟩
  · rintro ⟨v,h⟩
    let q := digit r+8*v
    obtain ⟨b,he⟩ := power_expansion n q
    have bound : digit r<8 := by unfold digit; split <;> decide
    refine ⟨5*q+8*b,?_,(coefficient_test r q b).mpr (by dsimp [q]; omega)⟩
    exact h ▸ he

theorem even_classes (r k : ℕ) : Pattern r (3^k) ↔ ExpClass (2*r) r k :=
  (pattern_coordinates r _).trans (exponent_class _ _ _)

theorem base_exponents (k : ℕ) : Pattern 0 (3^k) ↔ k%32=28 := by
  rw [even_classes]
  change (∃ b : ℕ, k=4*(7+8*b)) ↔ _
  constructor
  · rintro ⟨b,h⟩; omega
  · intro h; exact ⟨k/32,by omega⟩

theorem once_exponents (k : ℕ) : Pattern 1 (3^k) ↔ k%128=80 := by
  rw [even_classes]
  change (∃ b : ℕ, k=16*(5+8*b)) ↔ _
  constructor
  · rintro ⟨b,h⟩; omega
  · intro h; exact ⟨k/128,by omega⟩

/-- The starts 8u+1 and 3(8u+1)+2 meet at 9u+2 after three shortcuts. -/
theorem odd_bridge (u : ℕ) : landing 3 (8*u+1)=landing 3 (3*(8*u+1)+2) := by
  have l := landing_cylinder 3 1 u
  have h := landing_cylinder 3 5 (3*u)
  have lc : landing 3 1=2 ∧ oddCount 3 1=2 := by decide
  have hc : landing 3 5=2 ∧ oddCount 3 5=1 := by decide
  rw [lc.1,lc.2] at l
  rw [hc.1,hc.2] at h
  rw [show 8*u+1=1+2^3*u by ring,show 3*(1+2^3*u)+2=5+2^3*(3*u) by ring,l,h]
  ring

theorem lift_meeting {r x : ℕ} (pat : Pattern r x) :
    ∃ b, landing (2*r+8) (2*x+1)=27*b+11 ∧
      landing (2*r+8) (2*x+2)=27*b+11 := by
  obtain ⟨w,form,_⟩ := (pattern_coordinates r x).mp pat
  let u := 2^(2*r+1)*w
  have xu : x=8*u+1 := by
    rw [form,show 2*r+4=(2*r+1)+3 by omega,pow_add 2 (2*r+1) 3]; dsimp only [u]; ring
  have bridge : landing 3 x=landing 3 (3*x+2) := xu ▸ odd_bridge u
  have later : landing (2*r+7) x=landing (2*r+7) (3*x+2) := by
    rw [show 2*r+7=3+(2*r+4) by omega,clock_add 3 _ x,clock_add 3 _ (3*x+2),bridge]
  have h1 : shortcut (2*x+1)=3*x+2 := by simp [shortcut]; omega
  have h2 : shortcut (2*x+2)=x+1 := by simp [shortcut]
  obtain ⟨b,l,h⟩ := pattern_meeting pat
  exact ⟨b,by change landing (2*r+7) (shortcut (2*x+1))=_; rw [h1,←later,l],
    by change landing (2*r+7) (shortcut (2*x+2))=_; rw [h2,h]⟩

theorem odd_seed (a : ℕ) :
    landing 8 (256*a+99)=27*a+11 ∧ landing 8 (256*a+100)=27*a+11 := by
  have l := landing_cylinder 8 99 a
  have r := landing_cylinder 8 100 a
  have lp : landing 8 99=11 ∧ oddCount 8 99=3 := by decide
  have rp : landing 8 100=11 ∧ oddCount 8 100=3 := by decide
  rw [lp.1,lp.2] at l
  rw [rp.1,rp.2] at r
  constructor
  · rw [show 256*a+99=99+2^8*a by ring,l]; ring
  · rw [show 256*a+100=100+2^8*a by ring,r]; ring

theorem lifted_classes (r k : ℕ) :
    (∃ x, 3^(k+1)=2*x+1 ∧ Pattern r x) ↔ ExpClass (2*r+1) (r+1) k := by
  rw [←exponent_class]
  let M := 2^(2*r+4)
  have scale : 2^(2*r+1+4)=2*M := by dsimp [M]; rw [show 2*r+1+4=(2*r+4)+1 by omega,pow_succ]; ring
  constructor
  · rintro ⟨x,high,pat⟩
    obtain ⟨a,form,test⟩ := (pattern_coordinates r x).mp pat
    change x=1+M*a at form
    rw [form,pow_succ] at high
    have div : 3 ∣ 2^(2*r+1+4)*a := by
      refine ⟨3^k-1,?_⟩
      rw [scale,Nat.mul_assoc]
      have hp : 0<3^k := by positivity
      omega
    have cop : Nat.Coprime 3 (2^(2*r+1+4)) := (by decide : Nat.Coprime 3 2).pow_right _
    obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left div
    refine ⟨w,?_,?_⟩
    · rw [hw] at high
      rw [scale]; nlinarith only [high]
    · rwa [pow_succ,Nat.mul_assoc,←hw]
  · rintro ⟨w,h,test⟩
    refine ⟨1+M*(3*w),?_,(pattern_coordinates r _).mpr ⟨3*w,rfl,?_⟩⟩
    · rw [pow_succ 3 k,h,scale]; ring
    · rwa [pow_succ,Nat.mul_assoc] at test

private theorem from_previous {k t : ℕ} (ht : 0<t) (g : Good (3^k))
    (meet : landing t (3^(k+1))=landing t (3^(k+1)+1)) : Good (3^(k+1)) := by
  have odd := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=k))
  have same : shortcut (3^k)=shortcut (3^(k+1)+1) := by
    rw [pow_succ]; simp only [shortcut,if_neg (show ¬3^k%2=0 by omega),
      if_pos (show (3^k*3+1)%2=0 by omega)]; rw [Nat.mul_comm 3 (3^k)]
  cases t with
  | zero => omega
  | succ t =>
    change landing (t+1) (3^(k+1))=landing t (shortcut (3^(k+1)+1)) at meet
    rw [←same] at meet
    exact (landing_good _ _).mpr (meet ▸ (landing_good (t+1) (3^k)).mp g)

theorem even_induction {k r : ℕ} (hc : ExpClass (2*r) r (k+1)) :
    Good (3^k) → Good (3^(k+1)) := by
  obtain ⟨_,l,h⟩ := pattern_meeting ((even_classes _ _).mpr hc)
  exact fun g => from_previous (by omega) g (l.trans h.symm)

theorem odd_induction {k r : ℕ} (hc : ExpClass (2*r+1) (r+1) k) :
    Good (3^k) → Good (3^(k+1)) := by
  obtain ⟨x,hx,pat⟩ := (lifted_classes _ _).mpr hc
  obtain ⟨_,l,h⟩ := lift_meeting pat
  have meet : landing (2*r+8) (3^(k+1))=landing (2*r+8) (3^(k+1)+1) := by
    rw [hx,show 2*x+1+1=2*x+2 by omega]; exact l.trans h.symm
  exact fun g => from_previous (by omega) g meet

def Listed (k : ℕ) : Prop :=
  (∃ r, ExpClass (2*r) r k) ∨ (∃ r j, k=j+1 ∧ ExpClass (2*r+1) (r+1) j)

theorem all_iff_remaining : (∀ k, Good (3^k)) ↔
    ∀ k, 0<k → ¬Listed k → Good (3^k) := by
  constructor
  · exact fun h k _ _ => h k
  · intro rest k
    induction k with
    | zero => simpa using good_one
    | succ k ih =>
      by_cases h : Listed (k+1)
      · rcases h with ⟨r,he⟩ | ⟨r,j,e,ho⟩
        · exact even_induction he ih
        · have same : j=k := by omega
          subst j
          exact odd_induction ho ih
      · exact rest _ (by omega) h

end CollatzNeighborClasses
