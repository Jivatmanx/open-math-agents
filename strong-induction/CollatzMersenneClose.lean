import CollatzMersenneCloseSource
import CollatzFinalMod

/-! The two arms of the close-gap benchmark, and a gap-one source at every H. -/
namespace CollatzMersenneClose
open CollatzStrongInduction CollatzExactDepth CollatzPostRise CollatzFinalSigned
open CollatzNormalizedCatalogue CollatzTriplingCertificate CollatzMersenneCloseSource
open CollatzFinalLift CollatzFinalMod CollatzPostRiseSources
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 150000

def Row (k d t p l : ℕ) := landing t (X k)=landing t (X (k-d)) ∧
  oddCount t (X k)=p ∧ oddCount t (X (k-d))=l

private theorem representatives (k d t u : ℕ) (fit : d≤k)
    (res : X k ≡ 9^d*u+X d [MOD 2^t]) (small : u<2^t)
    : ∃ v, X (k-d)=u+2^t*v ∧ X k=(9^d*u+X d)+2^t*(9^d*v) := by
  have tr := translate (k-d) d
  rw [Nat.sub_add_cancel fit] at tr
  rw [tr] at res
  have mul := Nat.ModEq.add_right_cancel' (X d) res
  have cop : Nat.gcd (2^t) (9^d)=1 := (show Nat.Coprime (2:ℕ) 9 by decide).pow_left _ |>.pow_right _
  have lower := Nat.ModEq.cancel_left_of_coprime cop mul
  change X (k-d)%2^t=u%2^t at lower
  rw [Nat.mod_eq_of_lt small] at lower
  let v := X (k-d)/2^t
  have low : X (k-d)=u+2^t*v := by
    have e := Nat.mod_add_div (X (k-d)) (2^t);rw [lower] at e;exact e.symm
  have hi : X k=(9^d*u+X d)+2^t*(9^d*v) := by rw [tr,low];ring
  exact ⟨v,low,hi⟩

private theorem lift_row (k d t u p l : ℕ) (fit : d≤k)
    (res : X k ≡ 9^d*u+X d [MOD 2^t]) (small : u<2^t)
    (hit : landing t (9^d*u+X d)=landing t u)
    (pc : oddCount t (9^d*u+X d)=p) (lc : oddCount t u=l) (bal : l=p+2*d) :
    Row k d t p l := by
  obtain ⟨v,low,hi⟩ := representatives k d t u fit res small
  have coef : 3^p*9^d=3^l := by rw [bal,pow_add,pow_mul]; rfl
  unfold Row
  rw [hi,low,landing_cylinder,landing_cylinder,CollatzPowers.count_cylinder,
    CollatzPowers.count_cylinder,hit,pc,lc,←Nat.mul_assoc,coef]
  exact ⟨rfl,rfl,rfl⟩

private theorem fit_three (H : ℕ) (ge : 2≤H) : 3≤K H := by
  have p := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) ge
  dsimp [K];norm_num at p;omega

private theorem no_earlier (k d a u : ℕ) (fit : d≤k)
    (res : X k ≡ 9^d*u+X d [MOD 2^(a+1)]) (small : u<2^(a+1))
    (diff : landing a (9^d*u+X d)%2≠landing a u%2) :
    ∀ t≤a, landing t (X k)≠landing t (X (k-d)) := by
  obtain ⟨v,low,hi⟩ := representatives k d (a+1) u fit res small
  have sameBit (x n : ℕ) : landing a (x+2^(a+1)*n)%2=landing a x%2 := by
    rw [show 2^(a+1)*n=2^a*(2*n) by rw [pow_succ];ring,landing_cylinder,
      show 3^(oddCount a x)*(2*n)=2*(3^(oddCount a x)*n) by ring];omega
  intro t le contact
  have v1 := (clocks t (a-t) (X k)).1
  have v2 := (clocks t (a-t) (X (k-d))).1
  rw [show t+(a-t)=a by omega,contact] at v1
  rw [show t+(a-t)=a by omega] at v2
  have eq := congrArg (fun z : ℕ => z%2) (v1.trans v2.symm)
  rw [hi,low,sameBit,sameBit] at eq
  exact diff eq

theorem representative_two :
    let u := 325302554225451992789200078587459712235135101354
    let c := 131597771818778541830751640625050413959
    landing 158 u=c ∧ oddCount 158 u=80 ∧ landing 158 (81*u+10)=c ∧
      oddCount 158 (81*u+10)=76 := by decide +kernel

theorem gap_two_three (H : ℕ) (tag : H%2^156=99769) :
    Row (K H) 2 158 76 80 ∧ Row (K H) 3 158 76 82 := by
  have bound := Nat.mod_le H (2^156);rw [tag] at bound
  have fit := fit_three H (by omega)
  have high := residue 155 99769 H 42477420305358888258879376691142337239157436116 tag
    (by decide +kernel) (by decide +kernel)
  change X (K H)%2^158=42477420305358888258879376691142337239157436116 at high
  constructor
  · apply lift_row (K H) 2 158 325302554225451992789200078587459712235135101354 76 80 (by omega)
    · change X (K H)%2^158=_; rw [high];decide +kernel
    · decide +kernel
    · exact representative_two.2.2.1.trans representative_two.1.symm
    · exact representative_two.2.2.2
    · exact representative_two.2.1
    · decide
  · apply lift_row (K H) 3 158 36144728247272443643244453176384412470570566817 76 82 fit
    · change X (K H)%2^158=_; rw [high];decide +kernel
    all_goals decide +kernel

theorem gap_one_replay (H : ℕ) (tag : H%2^115=99769) : Row (K H) 1 117 59 61 := by
  have bound := Nat.mod_le H (2^115);rw [tag] at bound
  have fit := fit_three H (by omega)
  have high := residue 114 99769 H 6794978149087003049709252673662676 tag
    (by decide +kernel) (by decide +kernel)
  apply lift_row (K H) 1 117 111523997220863767525284949764880123 59 61 (by omega)
  · change X (K H)%2^117=_; rw [show X (K H)%2^117=6794978149087003049709252673662676 from high]; decide +kernel
  all_goals decide +kernel

theorem first_gap_one (H : ℕ) (tag : H%2^115=99769) :
    ∀ t≤116, landing t (X (K H))≠landing t (X (K H-1)) := by
  have lb := Nat.mod_le H (2^115);rw [tag] at lb
  have fit := fit_three H (by omega)
  have high := residue 114 99769 H 6794978149087003049709252673662676 tag (by decide +kernel) (by decide +kernel)
  apply no_earlier (K H) 1 116 111523997220863767525284949764880123 (by omega)
  · change X (K H)%2^117=_;rw [show X (K H)%2^117=6794978149087003049709252673662676 from high];decide +kernel
  all_goals decide +kernel

theorem first_gaps_two_three (H : ℕ) (tag : H%2^156=99769) :
    (∀ t≤157, landing t (X (K H))≠landing t (X (K H-2))) ∧
    (∀ t≤157, landing t (X (K H))≠landing t (X (K H-3))) := by
  have lb := Nat.mod_le H (2^156);rw [tag] at lb
  have fit := fit_three H (by omega)
  have high := residue 155 99769 H 42477420305358888258879376691142337239157436116 tag (by decide +kernel) (by decide +kernel)
  change X (K H)%2^158=42477420305358888258879376691142337239157436116 at high
  constructor
  · apply no_earlier (K H) 2 157 325302554225451992789200078587459712235135101354 (by omega)
    · change X (K H)%2^158=_;rw [high];decide +kernel
    all_goals decide +kernel
  · apply no_earlier (K H) 3 157 36144728247272443643244453176384412470570566817 fit
    · change X (K H)%2^158=_;rw [high];decide +kernel
    all_goals decide +kernel

private theorem target_arrival (H : ℕ) (large : 3≤H) : landing (E H+3) (3*Q H)=X (K H) := by
  have ix := index H
  have shape := (CollatzCrestCompanion.family_data H large).2.2.2.1
  change 3*Q H+1=2^(E H)*1 at shape
  have mer : 3*Q H=mers (2*K H) := by dsimp [mers];rw [←ix];omega
  rw [mer,ix]; exact normal_arrival _

theorem raw_meeting (H : ℕ) (tag : H%2^156=99769) :
    landing (E H+161) (3*Q H)=landing (E H+158) (3*b H) := by
  have lb := Nat.mod_le H (2^156); rw [tag] at lb
  obtain ⟨_,_,_,_,_,_,_,_,_,lo⟩ := source H (by omega)
  have hi := target_arrival H (by omega)
  have top := (clocks (E H+3) 158 (3*Q H)).1
  have bot := (clocks (E H) 158 (3*b H)).1
  rw [hi] at top; rw [lo] at bot
  exact top.trans ((gap_two_three H tag).1.1.trans bot.symm)

theorem benchmark_good (H : ℕ) (tag : H%2^156=99769) (prior : Prior (Q H)) : Good (3*Q H) := by
  have lb := Nat.mod_le H (2^156);rw [tag] at lb
  exact CollatzLatePowers.any_meeting (licensed H (by omega) prior).1 (raw_meeting H tag)

theorem unit_exact (H : ℕ) (positive : 0<H) :
    mers (E H-2)=3^(H+1)*U H ∧ U H%9=7 ∧ ¬3^(H+2)∣mers (E H-2) := by
  obtain ⟨f,tag,_,_⟩ := unit_spec H positive
  have form : mers (E H-2)=3^(H+1)*U H := by dsimp [mers];omega
  refine ⟨form,tag,?_⟩
  rintro ⟨n,eq⟩
  rw [form,show H+2=(H+1)+1 by omega,pow_succ 3 (H+1),Nat.mul_assoc] at eq
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(H+1)) eq
  omega

/-- An even Mersenne with a ternary factor has a strictly smaller ordinary
source for its normalization. Its size is checked separately against the prior. -/
theorem factor_route (j f u : ℕ) (jp : 0<j) (fp : 0<f) (up : 0<u)
    (form : mers (2*j)=3^f*u) :
    let w := 2^f*u-1
    0<w ∧ w<mers (2*j) ∧ landing (f+1) w=mers (2*j-1) ∧
      landing (f+2*j+3) w=X j := by
  intro w
  have two := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤f by omega)
  have grow := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : (2:ℕ)<3) (by omega : f≠0)) up
  have prod : 2≤2^f*u := by nlinarith only [Nat.mul_le_mul two (show 1≤u by omega)]
  have split : 2^(2*j)=2*2^(2*j-1) := by
    conv_lhs => rw [show 2*j=(2*j-1)+1 by omega,pow_succ]
    exact Nat.mul_comm _ _
  have ppos : 0<2^(2*j-1) := by positivity
  have near : 3^f*u-1=2*mers (2*j-1) := by dsimp [mers] at form ⊢;omega
  have start := (CollatzMersenneShadow.climb f u up).1
  change landing f w=3^f*u-1 at start
  have first := (clocks f 1 w).1
  rw [start,near] at first
  have even (x : ℕ) : landing 1 (2*x)=x := by change shortcut (2*x)=x;simp [shortcut]
  rw [even] at first
  have last := (clocks (f+1) (2*j+2) w).1
  rw [first,odd_arrival j jp,show f+1+(2*j+2)=f+2*j+3 by omega] at last
  exact ⟨by dsimp [w];omega,by dsimp [w];omega,first,last⟩

theorem cutoff_route (H : ℕ) (large : 11≤H) (prior : Prior (Q H)) :
    let w := 2^(H+1)*U H-1
    0<w ∧ 128*w<Q H ∧ Good w ∧ landing (E H+H+2) w=X (K H-1) := by
  intro w
  obtain ⟨wp,cut,_,_,_⟩ := preceding_pair H large prior
  obtain ⟨val,tag,_⟩ := unit_exact H (by omega)
  have ix := index H
  have big := fit_three H (by omega)
  have e : E H-2=2*(K H-1) := by omega
  rw [e] at val
  have route := factor_route (K H-1) (H+1) (U H) (by omega) (by omega) (by omega) val
  exact ⟨wp,cut,below_least prior wp cut,by simpa only [show H+1+2*(K H-1)+3=E H+H+2 by omega] using route.2.2.2⟩

private theorem finite_good {x t : ℕ} (hit : landing t x=1) : Good x :=
  (landing_good t x).mpr (hit.symm ▸ good_one)

private theorem join_small (H g t : ℕ) (large : 2≤H) (prior : Prior (Q H))
    (pos : 0<3^H-g) (earlierIx : 3^H-g≤K H-2)
    (meet : landing t (X (3^H))=landing t (X (3^H-g))) : Good (X (3^H)) :=
  CollatzLatePowers.any_meeting (earlier H _ large prior pos earlierIx) meet

/-- The finite bases, including H=0,1, use ordinary paths. In the last five rows
the source has already been rooted by the strictly decreasing Mersenne chain. -/
private theorem small_gap_one (H : ℕ) (small : H<11) (prior : Prior (Q H)) : Good (X (3^H)) := by
  interval_cases H
  · exact finite_good (t:=0) (by decide +kernel)
  · exact finite_good (t:=59) (by decide +kernel)
  · exact finite_good (t:=124) (by decide +kernel)
  · exact finite_good (t:=487) (by decide +kernel)
  · exact finite_good (t:=1140) (by decide +kernel)
  · exact finite_good (t:=3828) (by decide +kernel)
  · exact join_small 6 2 125 (by decide) prior (by decide) (by decide) (by decide +kernel)
  · exact join_small 7 1 101 (by decide) prior (by decide) (by decide) (by decide +kernel)
  · exact join_small 8 4 168 (by decide) prior (by decide) (by decide) (by decide +kernel)
  · exact join_small 9 14 352 (by decide) prior (by decide) (by decide) (by decide +kernel)
  · exact join_small 10 3 43 (by decide) prior (by decide) (by decide) (by decide +kernel)

/-- The original strict prior suffices for gap one at every exponent H. -/
theorem gap_one (H : ℕ) (prior : Prior (Q H)) : Good (mers (E H-2)) ∧ Good (X (K H-1)) := by
  have e : E H-2=2*3^H := by dsimp [E];omega
  have ix : K H-1=3^H := by simp [K]
  have pair : Good (mers (E H-2)) ↔ Good (X (K H-1)) := by
    rw [e,ix,landing_good (2*3^H+3) (mers (2*3^H)),normal_arrival]
  by_cases large : 11≤H
  · have gm := (preceding_pair H large prior).2.2.2.2
    exact ⟨gm,pair.mp gm⟩
  · have gx : Good (X (K H-1)) := ix.symm ▸ small_gap_one H (by omega) prior
    exact ⟨pair.mpr gx,gx⟩

/-- Gap one alone roots this larger residue class via the 117-step contact. -/
theorem benchmark_gap_one (H : ℕ) (tag : H%2^115=99769) (prior : Prior (Q H)) : Good (3*Q H) := by
  have lb := Nat.mod_le H (2^115);rw [tag] at lb
  exact (CollatzFinalRows.q_target H (by omega)).mpr
    (CollatzLatePowers.any_meeting (gap_one H prior).2 (gap_one_replay H tag).1)

theorem all_earlier (H j : ℕ) (large : 2≤H) (prior : Prior (Q H))
    (pos : 0<j) (old : j<K H) : Good (X j) := by
  by_cases last : j=K H-1
  · rw [last];exact (gap_one H prior).2
  · exact earlier H j large prior pos (by omega)

theorem raw_cutoff_meeting (H : ℕ) (tag : H%2^115=99769) (prior : Prior (Q H)) :
    let w := 2^(H+1)*U H-1
    0<w ∧ 128*w<Q H ∧ Good w ∧
      landing (E H+120) (3*Q H)=landing (E H+H+119) w := by
  intro w
  have lb := Nat.mod_le H (2^115);rw [tag] at lb
  obtain ⟨wp,cut,good,lo⟩ := cutoff_route H (by omega) prior
  change landing (E H+H+2) w=X (K H-1) at lo
  have high := (clocks (E H+3) 117 (3*Q H)).1
  have low := (clocks (E H+H+2) 117 w).1
  rw [target_arrival H (by omega)] at high
  rw [lo] at low
  exact ⟨wp,cut,good,high.trans ((gap_one_replay H tag).1.trans low.symm)⟩

#print axioms gap_two_three
#print axioms first_gap_one
#print axioms first_gaps_two_three
#print axioms raw_meeting
#print axioms benchmark_good
#print axioms gap_one
#print axioms benchmark_gap_one
#print axioms all_earlier
#print axioms raw_cutoff_meeting
end CollatzMersenneClose
