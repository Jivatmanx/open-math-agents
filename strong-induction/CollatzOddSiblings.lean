import CollatzStrongInduction

/-! Independent shortcut clocks on odd parents, with exact arithmetic blocks
for the even and odd power cases. All branches below use their supplied digits. -/
namespace CollatzOddSiblings
open CollatzStrongInduction

private theorem clocks (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut x)

private theorem odd_step {n : ℕ} (h : n%2=1) : 2*shortcut n=3*n+1 := by
  unfold shortcut; split_ifs <;> omega

private theorem halves (a n : ℕ) : landing a (2^a*n)=n := by
  induction a generalizing n with
  | zero => simp [landing]
  | succ a ih =>
    rw [pow_succ,show 2^a*2*n=2*(2^a*n) by ring,landing]
    simpa [shortcut] using ih n

private theorem ones (a n : ℕ) (pos : 0<n) :
    landing a (2^a*n-1)=3^a*n-1 := by
  induction a generalizing n with
  | zero => simp [landing]
  | succ a ih =>
    have nz : 0<2^a*n := by positivity
    have step : shortcut (2*(2^a*n)-1)=3*(2^a*n)-1 := by
      unfold shortcut; split_ifs <;> omega
    rw [show 2^(a+1)*n=2*(2^a*n) by rw [pow_succ]; ring,landing,step,
      show 3*(2^a*n)=2^a*(3*n) by ring,ih _ (by positivity),pow_succ]; ring

theorem sibling_meeting {x y m : ℕ} (hx : x%2=1) (hy : y%2=1)
    (pair : 3*x+1=4^m*(3*y+1)) : landing (2*m+1) x=shortcut y := by
  have xx := odd_step hx
  have yy := odd_step hy
  have eq : shortcut x=2^(2*m)*shortcut y := by
    rw [pow_mul]; change shortcut x=4^m*shortcut y
    nlinarith only [xx,pair,congrArg (fun z : ℕ => 4^m*z) yy]
  rw [landing,eq,halves]

private theorem mod_three (a : ℕ) : 2^a%3=1+a%2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod,ih,show 2%3=2 by decide]
    rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h] <;> omega

theorem same_odd_successor {x y a b c : ℕ}
    (hx : 3*x+1=2^a*c) (hy : 3*y+1=2^b*c) :
    (∃ m, 3*x+1=4^m*(3*y+1)) ∨ (∃ m, 3*y+1=4^m*(3*x+1)) := by
  have order {n u v : ℕ} (step : 3*u+1=2^n*(3*v+1)) :
      ∃ m, 3*u+1=4^m*(3*v+1) := by
    have residue := congrArg (fun z : ℕ => z%3) step
    have e : n%2=0 := by
      rw [Nat.mul_mod,mod_three,show (3*v+1)%3=1 by omega] at residue
      simp only [Nat.mul_one] at residue; omega
    use n/2
    have even : n=2*(n/2) := by omega
    calc
      3*u+1 = 2^n*(3*v+1) := step
      _ = 4^(n/2)*(3*v+1) := by
        conv_lhs => rw [even,pow_mul]
        rfl
  rcases le_total a b with h|h
  · obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le h
    apply Or.inr; apply order (n:=n)
    rw [hy,hx,en,pow_add]; ring
  · obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le h
    apply Or.inl; apply order (n:=n)
    rw [hx,hy,en,pow_add]; ring

theorem initial {j a w : ℕ} (p : 3^(j+1)+1=2^(a+1)*w) (hw : 0<w) :
    landing (a+1) (3^(j+1))=3^(a+1)*w-1 ∧ landing (a+1) (3^j)=w := by
  have congr : 3^(j+1)=2^(a+1)*w-1 := by omega
  have lo := odd_step (Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=j)))
  rw [pow_succ 3 j,pow_succ 2 a] at p
  have step : shortcut (3^j)=2^a*w := by nlinarith only [p,lo]
  exact ⟨by rw [congr,ones _ _ hw],by rw [landing,step,halves]⟩

theorem even_start {j t : ℕ} (p : 3^(j+1)=8*t+1) :
    landing 2 (3^(j+1))=6*t+1 ∧ landing 2 (3^j)=6*t+2 := by
  have ref := initial (j:=j) (a:=0) (w:=4*t+1) (by rw [p]; ring) (by omega)
  obtain ⟨h,l⟩ := ref
  rw [show 2=1+1 by decide,clocks,clocks 1 1 (3^j),h,l]
  simp only [landing,shortcut]; split_ifs <;> omega

theorem neighbor_laps (s n : ℕ) :
    landing (2*s) (4^s*n+1)=3^s*n+1 ∧ landing (2*s) (4^s*n+2)=3^s*n+2 := by
  induction s generalizing n with
  | zero => simp [landing]
  | succ s ih =>
    have pair (v : ℕ) :
        landing 2 (4*v+1)=3*v+1 ∧ landing 2 (4*v+2)=3*v+2 := by
      simp only [landing,shortcut]; constructor <;> split_ifs <;> omega
    obtain ⟨p,q⟩ := pair (4^s*n)
    obtain ⟨a,b⟩ := ih (3*n)
    rw [show 2*(s+1)=2+2*s by omega,clocks,clocks 2 (2*s) (4^(s+1)*n+2),
      pow_succ 4,show 4^s*4*n=4*(4^s*n) by ring,p,q,
      show 3*(4^s*n)=4^s*(3*n) by ring,a,b,pow_succ]; constructor <;> ring

theorem even_rise (r h : ℕ) (pos : 0<h) :
    landing (r+1) (2^(r+1)*h-2)=3^r*h-1 ∧
    landing (r+1) (2^(r+1)*h-1)=3^(r+1)*h-1 := by
  refine ⟨?_,ones _ _ pos⟩
  have v : 0<2^r*h := by positivity
  have step : shortcut (2^(r+1)*h-2)=2^r*h-1 := by
    rw [show 2^(r+1)*h=2*(2^r*h) by rw [pow_succ]; ring]
    unfold shortcut; split_ifs <;> omega
  rw [landing,step,ones _ _ pos]

theorem even_finish (g : ℕ) :
    (g%4=3 → landing 2 (g-1)=landing 2 (3*g-1)) ∧
    (g%4=1 → landing 2 (g-1)=g/4 ∧ landing 2 (3*g-1)=9*(g/4)+2) := by
  simp only [landing,shortcut]; constructor <;> intro h <;> split_ifs <;> omega

theorem even_outcome {s u r h : ℕ} (pos : 0<h) (shape : 3^s*u+3=2^(r+1)*h) :
    let g := 3^r*h
    let t := (2*s+(r+1))+2
    (g%4=3 → landing t (4^s*u+1)=landing t (4^s*u+2)) ∧
    (g%4=1 → landing t (4^s*u+1)=g/4 ∧ landing t (4^s*u+2)=9*(g/4)+2) := by
  have lower := (neighbor_laps s u).1
  have upper := (neighbor_laps s u).2
  have a := (even_rise r h pos).1
  have b := (even_rise r h pos).2
  have x : 3^s*u+1=2^(r+1)*h-2 := by omega
  have y : 3^s*u+2=2^(r+1)*h-1 := by omega
  dsimp only
  simp only [clocks (2*s+(r+1)) 2,clocks (2*s) (r+1),lower,upper,x,y,a,b,
    pow_succ 3 r,show 3^r*3*h=3*(3^r*h) by ring]
  exact even_finish _

private theorem bit_coefficient (d : ℕ) :
    ∃ u : ℕ, u%4=1 ∧ 3^(2^(d+1))=1+2^(d+3)*u := by
  induction d with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ d ih =>
    obtain ⟨u,md,eq⟩ := ih
    refine ⟨u+2^(d+2)*u^2,?_,?_⟩
    · rw [show 2^(d+2)*u^2=4*(2^d*u^2) by rw [pow_add]; ring]; omega
    · rw [pow_succ 2 (d+1),pow_mul 3 (2^(d+1)) 2,eq,
          show d+1+3=(d+3)+1 by omega,pow_succ 2 (d+3),pow_succ 2 (d+2)]; ring

theorem power_digit (d h : ℕ) :
    ∃ n : ℕ, n%4=h%4 ∧ 3^(2^(d+1)*h)=1+2^(d+3)*n := by
  obtain ⟨u,md,base⟩ := bit_coefficient d
  induction h with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ h ih =>
    obtain ⟨n,mn,eq⟩ := ih
    refine ⟨n+u+2^(d+3)*n*u,?_,?_⟩
    · rw [show 2^(d+3)*n*u=4*(2^(d+1)*n*u) by
        rw [show d+3=(d+1)+2 by omega,pow_add]; ring]
      omega
    · rw [Nat.mul_succ,pow_add,eq,base]; ring

theorem unlike_run (r h : ℕ) (pos : 0<h) :
    landing r (2^r*h-1)=3^r*h-1 ∧ landing r (2^r*h)=h := ⟨ones _ _ pos,halves _ _⟩

theorem odd_start {j w : ℕ} (odd : w%2=1) (p : 3^(j+1)+1=4*w) :
    landing 3 (3^(j+1))=(9*w-1)/2 ∧ landing 3 (3^j)=(3*w+1)/2 := by
  obtain ⟨a,b⟩ := initial (j:=j) (a:=1) p (by omega)
  rw [show 3=2+1 by decide,clocks,clocks 2 1 (3^j),a,b]
  simp only [landing,shortcut]; split_ifs <;> omega

theorem odd_prefix (s v : ℕ) :
    landing s (1+2^s*(3*v))=landing s 1+3*(3^(oddCount s 1)*v) ∧
    landing s (1+2^s*v)=landing s 1+3^(oddCount s 1)*v := by
  rw [landing_cylinder,landing_cylinder]; constructor <;> ring

theorem odd_split (B : ℕ) (odd : B%2=1) :
    (shortcut (3*B+1)%2=1 ↔ B%4=3) ∧ (shortcut (B+1)%2=1 ↔ B%4=1) ∧
    (shortcut (3*B+2)%2=1 ↔ B%4=3) ∧ (shortcut (B+2)%2=1 ↔ B%4=1) := by
  unfold shortcut; split_ifs <;> omega

private theorem lifted (t r b p : ℕ) (a : landing t r=b) (q : oddCount t r=p) (n : ℕ) :
    landing t (r+2^t*n)=b+3^p*n := by rw [landing_cylinder,a,q]

theorem five_parent (v : ℕ) :
    landing 4 (3*(32*v+5)+1)=6*v+1 ∧ landing 2 (32*v+5+1)=4*(6*v+1)+1 ∧
    landing 5 (3*(32*v+5)+1)=9*v+2 ∧ landing 5 (32*v+5+1)=9*v+2 := by
  have a := lifted 4 16 1 0 (by decide) (by decide) (6*v)
  have b := lifted 2 6 5 1 (by decide) (by decide) (8*v)
  have c := lifted 5 16 2 1 (by decide) (by decide) (3*v)
  have d := lifted 5 6 2 2 (by decide) (by decide) v
  constructor
  · convert a using 1 <;> ring_nf
  constructor
  · convert b using 1 <;> ring_nf
  constructor
  · convert c using 1 <;> ring_nf
  · convert d using 1 <;> ring_nf

theorem seven_parent (v : ℕ) :
    landing 6 (3*(128*v+49)+2)=18*v+7 ∧ landing 4 (128*v+49+2)=4*(18*v+7)+1 ∧
    landing 7 (3*(128*v+49)+2)=27*v+11 ∧ landing 7 (128*v+49+2)=27*v+11 := by
  have a := lifted 6 149 7 1 (by decide) (by decide) (6*v)
  have b := lifted 4 51 29 2 (by decide) (by decide) (8*v)
  have c := lifted 7 149 11 2 (by decide) (by decide) (3*v)
  have d := lifted 7 51 11 3 (by decide) (by decide) v
  constructor
  · convert a using 1 <;> ring_nf
  constructor
  · convert b using 1 <;> ring_nf
  constructor
  · convert c using 1 <;> ring_nf
  · convert d using 1 <;> ring_nf

set_option maxRecDepth 8192 in
theorem fixed_even : landing 213 (3^22)=485 ∧ landing 112 (3^21)=121 ∧
    landing 216 (3^22)=182 ∧ landing 113 (3^21)=182 ∧
    oddCount 216 (3^22)=119 ∧ oddCount 113 (3^21)=55 ∧
    landing 184 (3^22)=17813 ∧ landing 190 (3^22)=835 := by decide

end CollatzOddSiblings
