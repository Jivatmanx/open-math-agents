import CollatzStrongInduction

/-! Positive-integer certificates for alternative witnesses. The classification
of all bounded upper clocks is in the accompanying note and enumeration. -/
namespace CollatzPointwiseDescent
open CollatzStrongInduction

private theorem compose (a b x : ℕ) :
    landing (a+b) x=landing b (landing a x) := by
  induction a generalizing x with
  | zero => simp [landing]
  | succ a ih => rw [Nat.succ_add]; exact ih (shortcut x)

private theorem halves (t n : ℕ) : landing t (2^t*n)=n := by
  induction t generalizing n with
  | zero => simp [landing]
  | succ t ih =>
    rw [pow_succ,show 2^t*2*n=2*(2^t*n) by ring,landing]
    simpa [shortcut] using ih n

private theorem ones (t n : ℕ) (positive : 0<n) :
    landing t (2^t*n-1)=3^t*n-1 := by
  induction t generalizing n with
  | zero => simp [landing]
  | succ t ih =>
    have nz : 0<2^t*n := by positivity
    have step : shortcut (2*(2^t*n)-1)=3*(2^t*n)-1 := by
      unfold shortcut; split_ifs <;> omega
    rw [show 2^(t+1)*n=2*(2^t*n) by rw [pow_succ]; ring,landing,step,
      show 3*(2^t*n)=2^t*(3*n) by ring,ih _ (by omega),pow_succ]; ring

theorem even_exit {k v j : ℕ} (pos : 0<v) (exit : 3^(k+2)*v=4*j+3) :
    let z := 2^(k+3)*v-1
    let u := 2^k*(9*v)-1
    u%3=2 ∧ landing (k+5) z=landing (k+2) u ∧ landing 3 (9*z+2)=9*u+2 := by
  dsimp only
  have p : 0<2^k*v := by positivity
  have m : 0<2^k*(9*v) := by positivity
  have eligible : (2^k*(9*v)-1)%3=2 := by
    have e : 2^k*(9*v)=9*(2^k*v) := by ring
    rw [e]; omega
  have lo : 3^k*(9*v)=4*j+3 := by simpa [pow_add, Nat.mul_assoc] using exit
  have hi : 3^(k+3)*v=3*(4*j+3) := by
    rw [show k+3=(k+2)+1 by omega,pow_succ]
    nlinarith only [exit]
  refine ⟨eligible,?_,?_⟩
  · rw [show k+5=(k+3)+2 by omega,compose,ones _ _ pos,hi,
      compose k 2,ones k _ (by positivity),lo]
    simp only [landing,shortcut]; split_ifs <;> omega
  · let a := 2^k*v-1
    have x : 2^(k+3)*v-1=8*a+7 := by
      dsimp [a]; rw [show 2^(k+3)*v=8*(2^k*v) by rw [pow_add]; ring]; omega
    have y : 2^k*(9*v)-1=9*a+8 := by
      dsimp [a]; rw [show 2^k*(9*v)=9*(2^k*v) by ring]; omega
    rw [x,y]
    simp only [landing,shortcut]; split_ifs <;> omega

def rise (n : ℕ) := (2^357-1)+2^357*n
def detourBase : ℕ := 3^28*2^356-7861099
def detour (n : ℕ) := detourBase+2^356*(3^28*n)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
private theorem rise_seeds :
    landing 35 (2^357-1)=landing 34 detourBase ∧
    oddCount 35 (2^357-1)=35 ∧ oddCount 34 detourBase=7 ∧
    landing 357 (9*(2^357-1)+2)=landing 356 (9*detourBase+2) ∧
    oddCount 357 (9*(2^357-1)+2)=238 ∧ oddCount 356 (9*detourBase+2)=210 := by
  decide

set_option exponentiation.threshold 1024 in
theorem long_rise (n : ℕ) :
    (detour n)%3=2 ∧ landing 35 (rise n)=landing 34 (detour n) ∧
    landing 357 (9*rise n+2)=landing 356 (9*detour n+2) := by
  obtain ⟨lo,p,q,hi,v,w⟩ := rise_seeds
  have res : detourBase%3=2 := by decide
  have fact : 2^356*(3^28*n)=3*(2^356*3^27*n) := by ring
  unfold rise detour
  refine ⟨by rw [fact]; omega,?_,?_⟩
  · rw [show (2^357-1)+2^357*n=(2^357-1)+2^35*(2^322*n) by ring,
      show detourBase+2^356*(3^28*n)=detourBase+2^34*(2^322*3^28*n) by ring,
      landing_cylinder,landing_cylinder,lo,p,q]; ring
  · rw [show 9*((2^357-1)+2^357*n)+2=(9*(2^357-1)+2)+2^357*(9*n) by ring,
      show 9*(detourBase+2^356*(3^28*n))+2=(9*detourBase+2)+2^356*(9*3^28*n) by ring,
      landing_cylinder,landing_cylinder,hi,v,w]; ring

set_option maxRecDepth 8192 in
theorem long_rise_shorter (n t : ℕ) (hit : landing (35+t) (rise n)=1) :
    landing (34+t) (detour n)=1 ∧ (Good (9*rise n+2) ↔ Good (9*detour n+2)) := by
  obtain ⟨_,lo,hi⟩ := long_rise n
  rw [compose,lo] at hit
  refine ⟨(compose 34 t (detour n)).trans hit,?_⟩
  calc
    Good (9*rise n+2) ↔ Good (landing 357 (9*rise n+2)) := landing_good _ _
    _ ↔ Good (landing 356 (9*detour n+2)) := by rw [hi]
    _ ↔ Good (9*detour n+2) := (landing_good _ _).symm

def anchor : ℕ := 5972277415226550926
def core : ℕ := 388754480226567440
def source (v : ℕ) := anchor+2^61*(3*v)

set_option maxRecDepth 8192 in
private theorem clock_seeds :
    landing 61 anchor=core ∧ oddCount 61 anchor=36 ∧
    landing 42 (9*anchor+2)=389191+2^19*core ∧ oddCount 42 (9*anchor+2)=34 ∧
    landing 273 389191=2 ∧ oddCount 273 389191=161 ∧
    landing 318 2=2 ∧ oddCount 318 2=159 := by decide

theorem clock_lifts (v : ℕ) : landing 61 (source v)=core+3^37*v ∧
    landing 42 (9*source v+2)=389191+2^19*(core+3^37*v) := by
  obtain ⟨a,b,c,d,_⟩ := clock_seeds
  unfold source
  constructor
  · rw [landing_cylinder,a,b]; ring
  · rw [show 9*(anchor+2^61*(3*v))+2=(9*anchor+2)+2^42*(2^19*(27*v)) by ring,
      landing_cylinder,c,d]; ring

set_option exponentiation.threshold 1024 in
theorem short_clock (s v : ℕ) (shape : core+3^37*v=2^(254+s)) :
    (source v)%3=2 ∧ landing (315+s) (source v)=1 ∧
    landing 315 (9*source v+2)=landing 318 (9*2^(318+s)+2) := by
  obtain ⟨a,b⟩ := clock_lifts v
  obtain ⟨_,_,_,_,l,q,y,p⟩ := clock_seeds
  rw [shape] at a b
  refine ⟨by unfold source anchor; omega,?_,?_⟩
  · rw [show 315+s=61+(254+s) by omega,compose,a]; simpa using halves (254+s) 1
  · rw [show 315=42+273 by decide,compose,b,
      show 389191+2^19*2^(254+s)=389191+2^273*2^s by rw [pow_add]; ring,
      landing_cylinder,l,q,show 9*2^(318+s)+2=2+2^318*(9*2^s) by rw [pow_add]; ring,
      landing_cylinder,y,p]; ring

/- Binary modular powering verifies the large exponent without materializing
the power of two. -/
private def powResidue (M : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%M
  | f+1,n =>
    let p := powResidue M f (n/2)
    (p*p*2^(n%2))%M

private theorem powResidue_spec (M f n : ℕ) (hn : n<2^f) :
    powResidue M f n=(2^n)%M := by
  induction f generalizing n with
  | zero =>
    have z : n=0 := by simpa using hn
    simp [z,powResidue]
  | succ f ih =>
    rw [pow_succ] at hn
    rw [powResidue,ih _ (by omega)]
    have e : 2^n=2^(n/2)*2^(n/2)*2^(n%2) := by
      calc
        2^n=2^((n/2+n/2)+n%2) := by congr 1; omega
        _ = _ := by rw [pow_add,pow_add]
    have hmod : 2^(n/2)%M ≡ 2^(n/2) [MOD M] := by simp [Nat.ModEq]
    exact ((hmod.mul hmod).mul_right _).trans (by rw [e])

def exponentBase := 134794347044277887
def exponentPeriod := 300189270593998242

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem residues : 2^(exponentBase-64) ≡ core [MOD 3^37] ∧
    2^exponentPeriod ≡ 1 [MOD 3^37] := by
  constructor
  · unfold Nat.ModEq
    rw [←powResidue_spec (3^37) 60 (exponentBase-64) (by decide)]; decide
  · unfold Nat.ModEq
    rw [←powResidue_spec (3^37) 60 exponentPeriod (by decide)]; decide

theorem first_window_class (i : ℕ) :
    let m := exponentBase+exponentPeriod*i
    ∃ u t, u%3=2 ∧ t<m ∧ landing t u=1 ∧
      landing 315 (9*u+2)=landing 318 (9*2^m+2) := by
  dsimp only
  let s := exponentBase-318+exponentPeriod*i
  have e : exponentBase+exponentPeriod*i=318+s := by dsimp [s,exponentBase]; omega
  have splitPow : 254+s=(exponentBase-64)+exponentPeriod*i := by dsimp [s,exponentBase]; omega
  have modeq : 2^(254+s) ≡ core [MOD 3^37] := by
    rw [splitPow,pow_add,pow_mul]
    simpa using residues.1.mul (residues.2.pow i)
  have cb : core<3^37 := by decide
  change 2^(254+s)%3^37=core%3^37 at modeq
  have rem : 2^(254+s)%3^37=core := by rwa [Nat.mod_eq_of_lt cb] at modeq
  let v := 2^(254+s)/3^37
  have shape : core+3^37*v=2^(254+s) := by
    dsimp [v]; rw [←rem]; exact Nat.mod_add_div _ _
  obtain ⟨hu,hit,meet⟩ := short_clock s v shape
  refine ⟨source v,315+s,hu,by omega,hit,?_⟩
  rw [e]; exact meet


end CollatzPointwiseDescent
