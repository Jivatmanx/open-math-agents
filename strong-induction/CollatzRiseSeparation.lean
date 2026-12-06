import CollatzMersenneClose
import CollatzMixedExcess

/-! The normalized 23-step meeting, its licensed ordinary arms, and the
    census alternative for a projected core. The finite enumerations and
    measure and density estimates are documented in the companion proof. -/
namespace CollatzRiseSeparation
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzPostRiseClocks
open CollatzNormalizedCatalogue CollatzTriplingCertificate CollatzFinalSigned
open CollatzMixedCore CollatzMixedExcess
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

theorem control :
    landing 543 (mers 53)=1 ∧ landing 280 (mers 53)=161498335570867 ∧
    landing 82 (mers 56)=17055292031628452165216 ∧
    landing 79 (3*mers 53)=17055292031628452165216 ∧
    oddCount 82 (mers 56)=63 ∧ oddCount 79 (3*mers 53)=62 := by decide +kernel

/-- Before the final a shortcuts, an affordable prefix projects to the
    ordinary cycle. The source can be any positive integer below 4D+3. -/
theorem cheap_core (J l i r x u d : ℕ)
    (size : x+1 < 4*(3^J*u+1)) (positive : 0<d) (cap : d+1≤2^i*3^l)
    (fit : oddCount r x ≤ J+l)
    (hit : landing r x=2^i*3^l*(3^J*u)+d) :
    ∃ g, (g=1 ∨ g=2) ∧ landing r g=d ∧ oddCount r g=oddCount r x ∧
      x=g+2^r*(2^i*3^(J+l-oddCount r x)*u) := by
  let p := oddCount r x
  let v := 2^i*3^(J+l-p)*u
  have powers : 3^p*3^(J+l-p)=3^J*3^l := by
    rw [←pow_add,←pow_add,show p+(J+l-p)=J+l by dsimp [p];omega]
  have sizev : 3^p*v=2^i*3^l*(3^J*u) := by
    dsimp only [v]; nlinarith only [congrArg (fun n : ℕ => 2^i*u*n) powers]
  obtain ⟨g,gp,form,land,count⟩ := CollatzMixedVisitor.project r x v d p positive rfl
    (by rw [sizev];exact hit)
  have shift := CollatzVisitorClocks.shifted r g
  rw [count,land] at shift
  have width : 3^p*(g+1)≤2^r*(2^i*3^l) :=
    (by omega : 3^p*(g+1) ≤ 2^r*(d+1)).trans (Nat.mul_le_mul_left _ cap)
  have mult := Nat.mul_le_mul_right (3^J*u) width
  have bound : (g+1)*(3^J*u) ≤ 2^r*v := by
    exact Nat.le_of_mul_le_mul_left (show 3^p*((g+1)*(3^J*u)) ≤ 3^p*(2^r*v) by
      nlinarith only [mult,congrArg (fun n : ℕ => 2^r*n) sizev]) (by positivity)
  have small : (g+1)*(3^J*u+1) < 4*(3^J*u+1) := by
    nlinarith only [bound,form,size]
  have gc := Nat.lt_of_mul_lt_mul_right small
  exact ⟨g,by omega,land,count,form⟩

theorem census_alternative {J i a p e N O W : ℕ} (C : Core J i a p e)
    (ip : 1 ≤ i) (data : Records J N O W) (small : O < J) :
    N < C.g ∨ (i=1 ∧ C.l=0 ∧ C.c=1 ∧ W+1≤C.t+i) := by
  by_cases h : N<C.g
  · exact Or.inl h
  obtain ⟨tau,hit,count,time⟩ := data C.g C.gp (by omega)
  obtain ⟨row,evens,one,clock⟩ := cycle_cost C ip tau hit (by omega)
  exact Or.inr ⟨row,evens,one,by omega⟩

private theorem period (n z : ℕ) : ∃ w, X (n+2^23*z)=X n+2^23*w := by
  obtain ⟨v,powv⟩ := square_block 23 2 1
  rw [show 1+2^(2+1)*(1:ℕ)=9 by decide,show 23+2+1=26 by decide] at powv
  obtain ⟨b,bb⟩ := multiples z _ _ _ powv
  have first := CollatzFirstCrossing.native_form n
  have final := CollatzFirstCrossing.native_form (n+2^23*z)
  rw [pow_add,pow_mul,bb] at final
  refine ⟨9^n*b, ?_⟩
  nlinarith only [first,final]

theorem normalized (j : ℕ) (tag : j%2^23=26) :
    landing 23 (X (j+2))=landing 23 (X j) ∧
    oddCount 23 (X (j+2))=7 ∧ oddCount 23 (X j)=11 := by
  have decomp := Nat.mod_add_div j (2^23)
  rw [tag] at decomp
  obtain ⟨w,low⟩ := period 26 (j/2^23)
  rw [decomp] at low
  have base : 81*X 26+10=X 28 := by decide +kernel
  have high : X (j+2)=X 28+2^23*(81*w) := by
    rw [translate,low,←base]
    change 81*(X 26+2^23*w)+10=81*X 26+10+2^23*(81*w)
    ring
  have checks : landing 23 (X 28)=landing 23 (X 26) ∧
      oddCount 23 (X 28)=7 ∧ oddCount 23 (X 26)=11 := by decide +kernel
  rw [high,low,landing_cylinder,landing_cylinder,CollatzPowers.count_cylinder,
      CollatzPowers.count_cylinder,checks.1,checks.2.1,checks.2.2]
  exact ⟨by ring,rfl,rfl⟩

theorem index_residue (m : ℕ) (tag : m%2^23=1343145) :
    (m*3^610809-1)%2^23=26 := by
  have mm : m ≡ 1343145 [MOD 2^23] := by exact tag
  have pw := CollatzFinalMod.mpow_correct 3 20 610809 (2^23) (by decide)
  have finite : CollatzFinalMod.mpow 3 20 610809 (2^23)=3512099 := by decide +kernel
  rw [finite] at pw
  have prod := mm.mul pw
  change (m*3^610809)%2^23=(1343145*3512099)%2^23 at prod
  have val : (1343145*3512099)%2^23=27 := by decide
  rw [val] at prod
  omega

private theorem scale (f : ℕ) (large : 12≤f) : 96*2^f ≤ 3^f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  have grow := Nat.pow_le_pow_left (by decide : 2≤3) k
  rw [pow_add,pow_add]
  exact le_trans (by ring_nf; omega : 96*(2^12*2^k)≤3^12*2^k)
    (Nat.mul_le_mul_left _ grow)

/-- j is the smaller normalized index, h=2*j+4, and the lower cofactor
    is 2^(2*j+1)-1. Its ordinary lower arm is rooted before tripling. -/
theorem licensed (j f u : ℕ) (jp : 0<j) (large : 12≤f) (up : 0<u)
    (form : mers (2*(j+1))=3^f*u) (tag : j%2^23=26)
    (prior : Prior (mers (2*j+4)/3)) :
    let b := mers (2*j+1)
    0<b ∧ b<mers (2*j+4)/3 ∧ b%6=1 ∧ Good b ∧ Good (3*b) ∧
      landing (2*j+4+26) (mers (2*j+4))=landing (2*j+4+23) (3*b) ∧
      Good (mers (2*j+4)) := by
  intro b
  let q := mers (2*j+4)/3
  have powj : 2^(2*j)=4^j := by rw [pow_mul];rfl
  have bigger : 2^(2*(j+1))=4*4^j := by
    rw [show 2*(j+1)=2*j+2 by omega,pow_add,powj];ring
  have upper : 2^(2*j+4)=16*4^j := by rw [pow_add,powj];ring
  have bp : b=2*4^j-1 := by dsimp [b,mers];rw [pow_succ,powj,Nat.mul_comm]
  have pm := (by decide : (4:ℕ)≡1 [MOD 3]).pow j
  have fm : 4^j%3=1 := by simpa only [Nat.ModEq,one_pow,show (1:ℕ)%3=1 by decide] using pm
  have pp : 0<4^j := by positivity
  have qq : 3*q=4*(3^f*u)+3 := by
    dsimp [q,mers];rw [upper];dsimp [mers] at form;rw [bigger] at form;omega
  have budget : b<q ∧ b%6=1 ∧ 0<b := by
    dsimp [q,mers];rw [upper,bp];omega
  let w := 2^f*u-1
  obtain ⟨wp,_,arm,_⟩ := CollatzMersenneClose.factor_route (j+1) f u (by omega)
    (by omega) up form
  have result : landing (f+1) w=b := by
    change landing (f+1) (2^f*u-1)=mers (2*j+1)
    simpa only [show 2*(j+1)-1=2*j+1 by omega] using arm
  have compare := Nat.mul_le_mul_right u (scale f large)
  have cut : 128*w<q := by dsimp [w];nlinarith only [qq,compare,Nat.sub_le (2^f*u) 1]
  have root := below_least prior wp cut
  have gb : Good b := by rw [←result];exact (landing_good (f+1) w).mp root
  have paid := prior b budget.1 budget.2.1 gb
  let v := 2^(2*j-2)
  have vp : 0<v := by dsimp [v];positivity
  have split : 2^(2*j)=4*v := by
    conv_lhs => rw [show 2*j=2+(2*j-2) by omega,pow_add]
    rfl
  have bs : b=8*v-1 := by rw [bp,←powj,split];congr 1;ring
  have es : mers (2*j)=4*v-1 := by rw [mers,split]
  have jump : landing 3 (3*b)=landing 2 (mers (2*j)) := by
    rw [bs,es];exact (triple_switch v vp).1.trans (triple_switch v vp).2.symm
  have mid := (clocks 3 (2*j+1) (3*b)).1
  have earlier := (clocks 2 (2*j+1) (mers (2*j))).1
  rw [show 3+(2*j+1)=2*j+4 by omega,jump,←earlier,
      show 2+(2*j+1)=2*j+3 by omega,normal_arrival] at mid
  have high := normal_arrival (j+2)
  rw [show 2*(j+2)=2*j+4 by omega] at high
  have mt := (clocks (2*j+4+3) 23 (mers (2*j+4))).1
  have low := (clocks (2*j+4) 23 (3*b)).1
  rw [high,show 2*j+4+3+23=2*j+4+26 by omega,(normalized j tag).1] at mt
  rw [mid] at low
  have eq := mt.trans low.symm
  exact ⟨budget.2.2,budget.1,budget.2.1,gb,paid,eq,CollatzLatePowers.any_meeting paid eq⟩

private theorem factor (H m : ℕ) (hp : 0 < H) (mp : 0 < m) :
    ∃ u, 0 < u ∧ 4^(m*3^H)=1+3^(H+1)*u := by
  have seed := (unit_spec H hp).1
  rw [show E H-2=2*3^H by dsimp [E]; omega,pow_mul] at seed
  change 4^(3^H)=1+3^(H+1)*U H at seed
  obtain ⟨u,hu⟩ := multiples m _ _ _ seed
  rw [←pow_mul,Nat.mul_comm (3^H) m] at hu
  have pe : 1 ≤ m*3^H := Nat.mul_pos mp (by positivity)
  have bound := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) pe
  have nonzero : u≠0 := by intro zero; rw [zero] at hu; simp at hu; omega
  exact ⟨u,by omega,hu⟩

private theorem general_progression (H m : ℕ) (large : 11≤H) (mp : 0<m)
    (tagj : (m*3^H-1)%2^23=26) :
    let h := 2+2*(m*3^H)
    let b := mers (h-3)
    Prior (mers h/3) → Good b ∧ Good (3*b) ∧
      landing (h+26) (mers h)=landing (h+23) (3*b) ∧ Good (mers h) := by
  intro h b prior
  let v := m*3^H
  let j := v-1
  have jd : j%2^23=26 := tagj
  have lower := Nat.mod_le j (2^23)
  rw [jd] at lower
  have vpos : 2 ≤ v := by dsimp only [j] at lower;omega
  have ix : j+1=v := by dsimp [j];omega
  have he : h=2*j+4 := by change 2+2*v=2*j+4;omega
  have be : b=mers (2*j+1) := by change mers (h-3)=_;rw [show h-3=2*j+1 by omega]
  obtain ⟨u,up,hu⟩ := factor H m (by omega) mp
  have val : mers (2*(j+1))=3^(H+1)*u := by
    rw [mers,pow_mul,ix]
    change 4^(m*3^H)-1=_
    rw [hu]; omega
  rw [he] at prior
  obtain ⟨_,_,_,gb,paid,hit,good⟩ := licensed j (H+1) u (by omega) (by omega) up val jd prior
  rw [be,he]
  exact ⟨gb,paid,hit,good⟩

/-- The full licensed implication in the specified multiplier progression. -/
theorem progression (m : ℕ) (tag : m%2^23=1343145) :
    let h := 2+2*(m*3^610809)
    let b := mers (h-3)
    Prior (mers h/3) → Good b ∧ Good (3*b) ∧
      landing (h+26) (mers h)=landing (h+23) (3*b) ∧ Good (mers h) := by
  have lower := Nat.mod_le m (2^23)
  rw [tag] at lower
  exact general_progression 610809 m (by decide) (by omega) (index_residue m tag)

#print axioms control
#print axioms cheap_core
#print axioms census_alternative
#print axioms normalized
#print axioms index_residue
#print axioms licensed
#print axioms progression
end CollatzRiseSeparation
