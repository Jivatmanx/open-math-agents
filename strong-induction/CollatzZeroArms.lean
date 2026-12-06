import CollatzZeroRows

namespace CollatzZeroArms
open CollatzStrongInduction CollatzZero CollatzZeroRows
set_option autoImplicit false
set_option maxHeartbeats 2000000

def B (k g c : ℕ) := 3^(2*k+2-g)-c

theorem product (k g : ℕ) (fit : g≤2*k+2) :
    3^g*3^(2*k+2-g)=A k := by
  rw [←pow_add,show g+(2*k+2-g)=2*(k+1) by omega,pow_mul,A]
  rfl

theorem even8 (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=73+2048*W) :
    landing 12 (B k 4 1)=(3*W+1)/2 := by
  let x := (3:ℕ)^(2*k+2-4)
  let v := W/2
  have lin : 81*x=2121+4096*v := by
    have eq := product k 4 (by omega)
    change 81*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 2225 633 lin (by decide) (by decide)
  let u := x/4096
  have xp : x=633+4096*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=25+162*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 4 1=632+2^12*(1*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 12 632=38 ∧ oddCount 12 632=5 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd4 (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+128*W) :
    landing 8 (B k 0 1)=(3*W+1)/2 := by
  let x := (3:ℕ)^(2*k+2-0)
  let v := W/2
  have lin : 1*x=169+256*v := by
    have eq := product k 0 (by omega)
    change 1*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 1 169 lin (by decide) (by decide)
  let u := x/256
  have xp : x=169+256*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=1+2*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 0 1=168+2^8*(1*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 8 168=2 ∧ oddCount 8 168=1 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd7 (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+1024*W) :
    landing 11 (B k 2 1)=(3*W+1)/2 := by
  let x := (3:ℕ)^(2*k+2-2)
  let v := W/2
  have lin : 9*x=1065+2048*v := by
    have eq := product k 2 (by omega)
    change 9*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 1593 801 lin (by decide) (by decide)
  let u := x/2048
  have xp : x=801+2048*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=7+18*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 2 1=800+2^11*(1*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 11 800=11 ∧ oddCount 11 800=3 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd9 (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+4096*W) :
    landing 13 (B k 4 1)=(3*W+1)/2 := by
  let x := (3:ℕ)^(2*k+2-4)
  let v := W/2
  have lin : 81*x=4137+8192*v := by
    have eq := product k 4 (by omega)
    change 81*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 2225 5209 lin (by decide) (by decide)
  let u := x/8192
  have xp : x=5209+8192*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=103+162*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 4 1=5208+2^13*(1*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 13 5208=155 ∧ oddCount 13 5208=5 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd13 (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+65536*W) :
    landing 17 (B k 6 7)=(3*W+1)/2 := by
  let x := (3:ℕ)^(2*k+2-6)
  let v := W/2
  have lin : 729*x=65577+131072*v := by
    have eq := product k 6 (by omega)
    change 729*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 23913 128465 lin (by decide) (by decide)
  let u := x/131072
  have xp : x=128465+131072*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=1429+1458*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 6 7=128458+2^17*(1*u) := by
    change x-7=_; rw [xp]; omega
  have word : landing 17 128458=2144 ∧ oddCount 17 128458=7 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem even7high (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=73+1024*W) :
    landing 10 (B k 5 1)=3*W+2 := by
  let x := (3:ℕ)^(2*k+2-5)
  let v := W/2
  have lin : 243*x=1097+2048*v := by
    have eq := product k 5 (by omega)
    change 243*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 59 1235 lin (by decide) (by decide)
  let u := x/2048
  have xp : x=1235+2048*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=293+486*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 5 1=1234+2^10*(2*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 10 1234=881 ∧ oddCount 10 1234=6 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem even7low (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=73+1024*W) :
    landing 10 (B k 5 10)=(W-2)/3 ∧ W=3*((W-2)/3)+2 := by
  let x := (3:ℕ)^(2*k+2-5)
  let v := W/2
  have lin : 243*x=1097+2048*v := by
    have eq := product k 5 (by omega)
    change 243*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 59 1235 lin (by decide) (by decide)
  let u := x/2048
  have xp : x=1235+2048*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=293+486*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 5 10=1225+2^10*(2*u) := by
    change x-10=_; rw [xp]; omega
  have word : landing 10 1225=97 ∧ oddCount 10 1225=4 := by decide +kernel
  constructor
  · rw [bp,landing_cylinder,word.1,word.2,wform]; omega
  · rw [wform]; omega

theorem odd8high (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+2048*W) :
    landing 11 (B k 5 1)=3*W+2 := by
  let x := (3:ℕ)^(2*k+2-5)
  let v := W/2
  have lin : 243*x=2089+4096*v := by
    have eq := product k 5 (by omega)
    change 243*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 2107 2419 lin (by decide) (by decide)
  let u := x/4096
  have xp : x=2419+4096*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=287+486*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 5 1=2418+2^11*(2*u) := by
    change x-1=_; rw [xp]; omega
  have word : landing 11 2418=863 ∧ oddCount 11 2418=6 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd8low (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+2048*W) :
    landing 11 (B k 5 10)=W-1 := by
  let x := (3:ℕ)^(2*k+2-5)
  let v := W/2
  have lin : 243*x=2089+4096*v := by
    have eq := product k 5 (by omega)
    change 243*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 2107 2419 lin (by decide) (by decide)
  let u := x/4096
  have xp : x=2419+4096*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=287+486*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 5 10=2409+2^11*(2*u) := by
    change x-10=_; rw [xp]; omega
  have word : landing 11 2409=286 ∧ oddCount 11 2409=5 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd12high (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+32768*W) :
    landing 15 (B k 6 7)=3*W+2 := by
  let x := (3:ℕ)^(2*k+2-6)
  let v := W/2
  have lin : 729*x=32809+65536*v := by
    have eq := product k 6 (by omega)
    change 729*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 23913 30161 lin (by decide) (by decide)
  let u := x/65536
  have xp : x=30161+65536*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=671+1458*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 6 7=30154+2^15*(2*u) := by
    change x-7=_; rw [xp]; omega
  have word : landing 15 30154=2015 ∧ oddCount 15 30154=7 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

theorem odd12low (k W : ℕ) (big : 20≤k) (odd : W%2=1)
    (form : A k=41+32768*W) :
    landing 15 (B k 9 7)=W-1 := by
  let x := (3:ℕ)^(2*k+2-9)
  let v := W/2
  have lin : 19683*x=32809+65536*v := by
    have eq := product k 9 (by omega)
    change 19683*x=A k at eq
    rw [eq,form]; dsimp [v]; omega
  have xr := residue_of_product _ _ _ _ _ 22731 47235 lin (by decide) (by decide)
  let u := x/65536
  have xp : x=47235+65536*u := by dsimp [u]; rw [←xr,Nat.mod_add_div]
  have wform : W=28373+39366*u := by
    rw [xp] at lin; dsimp [v] at lin; clear xr xp form; omega
  have bp : B k 9 7=47228+2^15*(2*u) := by
    change x-7=_; rw [xp]; omega
  have word : landing 15 47228=28372 ∧ oddCount 15 47228=9 := by decide +kernel
  rw [bp,landing_cylinder,word.1,word.2,wform]; omega

end CollatzZeroArms
