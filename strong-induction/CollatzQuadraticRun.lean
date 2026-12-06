import CollatzQuadraticExit

/-! At the end of the odd shortcut from the target core and its subsequent
halvings, balanced contact is equivalent to the single signed test at exit. -/
namespace CollatzQuadraticRun
open CollatzStrongInduction CollatzExactDepth CollatzFinalSigned CollatzFinalLift
open CollatzQuadraticExit CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem signs (D : ℤ) (pos : 0<D) (unit : D%2=1) (t : ℕ) (a : ℤ)
    (inside : -D<3*a) : -D<3*atS D t a ∧
      ((0<a ∨ 0<count D t a) → 0<atS D t a) := by
  induction t generalizing a with
  | zero => simpa [atS,count] using inside
  | succ t ih =>
    by_cases ev : a%2=0
    · have sm : -D<3*(a/2) := by omega
      obtain ⟨range,yes⟩ := ih (a/2) sm
      simp only [atS,count,bit,step,if_pos ev,Nat.zero_add]
      exact ⟨range,fun h => yes (by omega)⟩
    · have nextPos : 0<(3*a+D)/2 := by omega
      obtain ⟨range,yes⟩ := ih ((3*a+D)/2) (by omega)
      simp only [atS,count,bit,step,if_neg ev]
      exact ⟨range,fun _ => yes (Or.inl nextPos)⟩

private theorem inside (d : ℕ) (five : 5≤d) : -denom d<3*numerator d := by
  have size := Nat.pow_le_pow_right (by decide : 0<(9:ℕ)) five
  have form := CollatzFirstCrossing.native_form d
  have sizeZ := (show (9:ℤ)^5≤9^d by exact_mod_cast size)
  have formZ := congrArg (fun n : ℕ => (n:ℤ)) form
  push_cast at formZ
  dsimp [denom,den,numerator]; norm_num at sizeZ; omega

private theorem no_more_odds (D A : ℤ) (o C : ℕ) (pos : 0<D) (range : -D<3*A)
    (cases : 0<A ∨ 2≤o) (least : 3^o≤C+2^o)
    (eq : D=3^o*A+D*C) : o=0 := by
  by_contra bad
  have bigger := Nat.pow_lt_pow_left (by decide : (2:ℕ)<3) bad
  have one : (1:ℤ)≤C := by omega
  rcases cases with pa|two
  · have plus : 0<(3:ℤ)^o*A := mul_pos (by positivity) pa
    have excess := mul_nonneg (le_of_lt pos) (show 0≤(C:ℤ)-1 by omega)
    nlinarith only [plus,excess,eq]
  · let m := o-1
    have om : o=m+1 := by dsimp [m];omega
    have gt := Nat.pow_lt_pow_left (by decide : (2:ℕ)<3) (show m≠0 by dsimp [m];omega)
    rw [om,pow_succ,pow_succ] at least
    have more : 3^m+1≤C := by omega
    have moreZ : (3:ℤ)^m+1≤C := by exact_mod_cast more
    have p1 := mul_pos (show 0<(3:ℤ)^m by positivity) (show 0<3*A+D by omega)
    have p2 := mul_nonneg (le_of_lt pos) (show 0≤(C:ℤ)-3^m-1 by omega)
    rw [om,pow_succ] at eq
    nlinarith only [eq,p1,p2]

theorem through_run_iff (k t w d n core : ℕ) (fit : d≤k) (five : 5≤d)
    (clock : 8≤t) (odd : w%2=1) (form : 9*X k+140=2^t*w)
    (splitCore : 3*w+1=2^(n+1)*core) :
    BalancedAt k d (t+(n+1)) ↔ Pass t d := by
  refine ⟨?_,fun c => later (by omega) (stop k t w d fit clock odd form c)⟩
  intro hit
  let D := denom d
  let A := atS D t (numerator d)
  let p := count D t (numerator d)
  let y := landing t (X (k-d))
  let o := oddCount (n+1) y
  let C := CollatzPowers.offset (n+1) y
  have pos : (0:ℤ)<D := by dsimp [D,denom,den]; positivity
  have unit : D%2=1 := by rw [show D=9*den d by rfl,Int.mul_emod,den_odd];decide
  have sign : -D<3*A ∧ ((0<numerator d ∨ 0<p) → 0<A) :=
    signs D pos unit t (numerator d) (inside d five)
  have twice : 3*w+1=2*(2^n*core) := by rw [splitCore,pow_succ];ring
  have first : shortcut w=2^n*core := by rw [shortcut,if_neg (by omega),twice];omega
  obtain ⟨halves,evens⟩ := CollatzRunVisitors.halves n core
  have trip : landing (n+1) w=core ∧ oddCount (n+1) w=1 := by
    simp only [landing,oddCount,first,halves,evens,odd,Nat.add_zero,and_self]
  obtain ⟨value,counts⟩ := exit k t w clock form
  obtain ⟨tv,tp⟩ := clocks t (n+1) (X k)
  obtain ⟨vv,vp⟩ := clocks t (n+1) (X (k-d))
  rw [value,trip.1] at tv
  rw [value,counts,trip.2] at tp
  obtain ⟨v,pc⟩ := visitor k d t w fit form
  change D*(y:ℤ)=A+3^p*(w:ℤ) at v
  change oddCount t (X (k-d))=p at pc
  change oddCount (t+(n+1)) (X (k-d))=oddCount t (X (k-d))+o at vp
  have grade := hit.2
  have sum : p+o=2*d+3 := by omega
  have landed : landing (n+1) y=core := vv.symm.trans (hit.1.symm.trans tv)
  have tail := CollatzPowers.affine (n+1) y
  change 2^(n+1)*landing (n+1) y=3^o*y+C at tail
  rw [landed,←splitCore] at tail
  have tailZ := congrArg (fun e : ℕ => (e:ℤ)) tail
  push_cast at tailZ
  have coef : (3:ℤ)^o*3^p=3*D := by
    rw [←pow_add,show o+p=2*d+3 by omega,pow_add]; dsimp [D,denom];rw [den_pow];ring
  have eq : D=3^o*A+D*C := by
    nlinarith only [congrArg (fun e : ℤ => D*e) tailZ,
      congrArg (fun e : ℤ => (3:ℤ)^o*e) v,congrArg (fun e : ℤ => e*(w:ℤ)) coef]
  have cases : 0<A ∨ 2≤o := by
    rcases Nat.eq_zero_or_pos p with hp|hp
    · exact Or.inr (by omega)
    · exact Or.inl (sign.2 (Or.inr hp))
  have zero := no_more_odds D A o C pos sign.1 cases (minimum_offset (n+1) y) eq
  have plain := CollatzRunVisitors.even_identity (n+1) y zero
  rw [landed,←splitCore] at plain
  have off0 : C=0 := by rw [zero,pow_zero,one_mul] at tail; omega
  rw [zero,pow_zero,one_mul,off0,Nat.cast_zero,mul_zero,add_zero] at eq
  exact ⟨eq.symm,by change p=2*d+3;omega⟩

#print axioms through_run_iff

theorem actual (H t w n core : ℕ) (tag : H%64=57) (odd : w%2=1)
    (value : 3^(CollatzPostRise.E H+2)+1111=2^(t+3)*w)
    (splitCore : 3*w+1=2^(n+1)*core) :
    (∃ d, 5≤d ∧ d<K H ∧ ∃ a, a≤t+(n+1) ∧ BalancedAt (K H) d a) ↔
    (∃ d, 5≤d ∧ d<K H ∧ 2*d+3≤t ∧ Pass t d) := by
  rw [arithmetic,show 2^(t+3)*w=8*(2^t*w) by rw [pow_add];ring] at value
  have form : 9*X (K H)+140=2^t*w := by omega
  have clock := minimum H t w tag odd form
  constructor
  · rintro ⟨d,low,high,a,le,hit⟩
    have cert := (through_run_iff (K H) t w d n core (by omega) low clock odd form splitCore).mp (later le hit)
    have cap := count_le (denom d) (numerator d) t
    rw [cert.2] at cap
    exact ⟨d,low,high,cap,cert⟩
  · rintro ⟨d,low,high,_,cert⟩
    exact ⟨d,low,high,t+1,by omega,stop (K H) t w d (by omega) clock odd form cert⟩

#print axioms actual
end CollatzQuadraticRun
