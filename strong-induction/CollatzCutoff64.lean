import CollatzTriplingCertificate
import CollatzMersenneHeight

/-! Independent verification of crossing_cutoff_64.py, SHA-256
6e4a51af3cf719ecf17f4eaedc4c5c57a59bb4d65781f724f26377337e8410bf.
Backward arithmetic recovers the lines. Every semantic C step points forward.
The certified object is a bounded route rooted at 1. -/
namespace CollatzCutoff64
open CollatzStrongInduction CollatzMersenneHeight
open CollatzTriplingCertificate (Line Op)

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

structure Row where
  stride : ℕ
  rep : ℕ
  word : String
  deriving DecidableEq

def specialGroup : ℕ → List Row
  | 3 => [⟨432, 3, "C"⟩]
  | 7 => [⟨432, 7, "DDDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHH"⟩]
  | 15 => [⟨1296, 15, "OODDDDDDIIDIDIIICOHHHHHHOHCOHHII"⟩, ⟨1296, 447, "COOHCOHHII"⟩, ⟨1296, 879, "DDDDIDIICOHOHCOHHIDDIDICOOHHICOHOHHHHIIII"⟩]
  | 19 => [⟨432, 19, "DDII"⟩]
  | 27 => [⟨432, 27, "DDIDICOOHHICOHHII"⟩]
  | 31 => [⟨432, 31, "OOH"⟩]
  | 39 => [⟨432, 39, "C"⟩]
  | 43 => [⟨432, 43, "COH"⟩]
  | 51 => [⟨432, 51, "DDII"⟩]
  | 55 => [⟨432, 55, "COOHHI"⟩]
  | 63 => [⟨432, 63, "DDICODDIDIICOHOHCOHOHHHHIIII"⟩]
  | 67 => [⟨432, 67, "OOH"⟩]
  | 75 => [⟨432, 75, "C"⟩]
  | 79 => [⟨1296, 79, "DDDDICOOOOOHHIDIIIIDICOOHOOHHICOHOHHHHIIII"⟩, ⟨1296, 511, "DDDDIDICOOHHICOHHIDDIDICOOHHIDIDICOOHHHHHHHHI"⟩, ⟨3888, 943, "COOHOOHHI"⟩, ⟨3888, 2239, "DDDDIDIICOHOHCOHHIDDIDICOOHHIDIDICOOHHHHHHHHI"⟩, ⟨3888, 3535, "DDDICOOOOHCOHHOHHIDIDDIDDIIDIIICOHHHHOOHHOHHI"⟩]
  | 87 => [⟨432, 87, "DDDDIDICOOHHICOHHIDDIDICOOHHIDIDICOOHHHHHHIICOHHII"⟩]
  | 91 => [⟨432, 91, "COOOHHIDII"⟩]
  | 99 => [⟨432, 99, "DDII"⟩]
  | 103 => [⟨432, 103, "OOH"⟩]
  | 111 => [⟨432, 111, "C"⟩]
  | 115 => [⟨432, 115, "DDII"⟩]
  | 123 => [⟨864, 123, "DDDIDIIDDDICOOOOHOHHOOHHIDIIDIDICOOHHHHHHIIDII"⟩, ⟨864, 555, "DIDII"⟩]
  | 127 => [⟨432, 127, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHI"⟩]
  | 135 => [⟨432, 135, "DDIDICOOHHICOHHII"⟩]
  | 139 => [⟨432, 139, "OOH"⟩]
  | 147 => [⟨432, 147, "C"⟩]
  | 151 => [⟨432, 151, "COH"⟩]
  | 159 => [⟨432, 159, "DDDDIDDDICOOOOHHIDIIICOHHHHICOHHIDDIDICOOHHICOHOHHHHIIII"⟩]
  | 163 => [⟨432, 163, "DDII"⟩]
  | 171 => [⟨432, 171, "DDIDDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHICOHHII"⟩]
  | 175 => [⟨432, 175, "OOH"⟩]
  | 183 => [⟨432, 183, "C"⟩]
  | 187 => [⟨432, 187, "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDII"⟩]
  | 195 => [⟨432, 195, "DDII"⟩]
  | 199 => [⟨432, 199, "DDDICOOOOHHIDIIICOHHHHI"⟩]
  | 207 => [⟨432, 207, "DDICODDICOOOHHIDIICOHOHHHHIIII"⟩]
  | 211 => [⟨432, 211, "OOH"⟩]
  | 219 => [⟨432, 219, "C"⟩]
  | 223 => [⟨432, 223, "ODDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHH"⟩]
  | 231 => [⟨1296, 231, "DDDDIDIICOHOHCOHHIDDIDICOOHHIDIDICOOHHHHHHIICOHHII"⟩, ⟨1296, 1095, "COOHCOHHII"⟩, ⟨1296, 663, "DDICOOOOHODDIIIIDDIICOHOOHOOHHHHHHIII"⟩]
  | 235 => [⟨432, 235, "COOOHHIDII"⟩]
  | 243 => [⟨432, 243, "DDII"⟩]
  | 247 => [⟨432, 247, "OOH"⟩]
  | 255 => [⟨432, 255, "C"⟩]
  | 259 => [⟨432, 259, "COH"⟩]
  | 267 => [⟨432, 267, "DDDDIDDDICOOOOHHIDIIICOHHHHICOHHIDDIDICOOHHIDIDICOOHHHHHHOHHIDII"⟩]
  | 271 => [⟨432, 271, "COOHHI"⟩]
  | 279 => [⟨432, 279, "DDIDDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHICOHHII"⟩]
  | 283 => [⟨432, 283, "OOH"⟩]
  | 291 => [⟨432, 291, "C"⟩]
  | 295 => [⟨864, 295, "DDDDDICOOOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIIICOHHOOHHIDIII"⟩, ⟨864, 727, "DDIII"⟩]
  | 303 => [⟨432, 303, "DDDDIDICOOHHICOHHIDDIDICOOHHICOHOHHHHIIII"⟩]
  | 307 => [⟨432, 307, "DDII"⟩]
  | 315 => [⟨432, 315, "DDIDDDICOOOOHHIDIIICOHHHHICOHHII"⟩]
  | 319 => [⟨432, 319, "OOH"⟩]
  | 327 => [⟨432, 327, "C"⟩]
  | 331 => [⟨432, 331, "CODDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDII"⟩]
  | 339 => [⟨432, 339, "DDII"⟩]
  | 343 => [⟨432, 343, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHI"⟩]
  | 351 => [⟨432, 351, "DDIDICOOHHICOHHII"⟩]
  | 355 => [⟨432, 355, "OOH"⟩]
  | 363 => [⟨432, 363, "C"⟩]
  | 367 => [⟨432, 367, "COH"⟩]
  | 375 => [⟨432, 375, "DDDDIDDDICOOOOHHIDIIICOHHHHICOHHIDDIDICOOHHIDIDICOOHHHHHHIICOHHII"⟩]
  | 379 => [⟨432, 379, "COOHHI"⟩]
  | 387 => [⟨432, 387, "DDII"⟩]
  | 391 => [⟨432, 391, "OOH"⟩]
  | 399 => [⟨432, 399, "C"⟩]
  | 403 => [⟨432, 403, "DDII"⟩]
  | 411 => [⟨432, 411, "DDDDIDICOOHHICOHHIDDIDICOOHHIDIDICOOHHHHHHOHHIDII"⟩]
  | 415 => [⟨432, 415, "DDDICOOOOHHIDIIICOHHHHI"⟩]
  | 423 => [⟨432, 423, "DDIDDDICOOOOHHIDIIICOHHHHICOHHII"⟩]
  | 427 => [⟨432, 427, "OOH"⟩]
  | _ => []

def group (r : ℕ) : List Row :=
  if r%2=0 then [⟨432,r,"D"⟩]
  else if r%4=1 then [⟨432,r,"DI"⟩]
  else if r%3=2 then [⟨432,r,"O"⟩]
  else specialGroup r

def rows := (List.range 432).flatMap fun i => group (i+2)

private def decode : Char → Op
  | 'D' => .double
  | 'H' => .halve
  | 'O' => .odd
  | 'I' => .parent
  | 'C' => .triple
  | _ => .invalid

def prev (op : Op) (y : Line) : Line :=
  match op with
  | .double => ⟨y.base/2,y.slope/2⟩
  | .halve => ⟨2*y.base,2*y.slope⟩
  | .odd => ⟨(2*y.base-1)/3,2*y.slope/3⟩
  | .parent => ⟨(3*y.base+1)/2,3*y.slope/2⟩
  | .triple => ⟨y.base/3,y.slope/3⟩
  | .invalid => y

def cap (d k : ℕ) (x target : Line) :=
  d*x.base≤k*target.base ∧ d*x.slope≤k*target.slope
instance (d k : ℕ) (x y : Line) : Decidable (cap d k x y) := by unfold cap; infer_instance

theorem cap_at (d k : ℕ) (x y : Line) (h : cap d k x y) (t : ℕ) :
    d*x.atN t≤k*y.atN t := by
  dsimp only [Line.atN]
  nlinarith only [h.1,Nat.mul_le_mul_right t h.2]

private def frame (x target : Line) := 0<x.base ∧ 0<x.slope ∧ cap 171 166940 x target
private instance (x y : Line) : Decidable (frame x y) := by unfold frame; infer_instance

private def doubleEq (x y : Line) := y.base=2*x.base ∧ y.slope=2*x.slope
private def oddEq (x y : Line) :=
  x.base%2=1 ∧ x.slope%2=0 ∧ 2*y.base=3*x.base+1 ∧ 2*y.slope=3*x.slope
def legal (x y target : Line) : Op → Prop
  | .double => doubleEq x y
  | .halve => doubleEq y x
  | .odd => oddEq x y
  | .parent => oddEq y x
  | .triple => x.base%6=1 ∧ x.slope%6=0 ∧ y.base=3*x.base ∧ y.slope=3*x.slope ∧ cap 511 29089 x target
  | .invalid => False
instance (x y n : Line) (op : Op) : Decidable (legal x y n op) := by
  cases op <;> simp only [legal,doubleEq,oddEq] <;> infer_instance

private def reverseCheck (target : Line) : List Op → Line → Bool
  | [],x => decide (frame x target ∧ x.base<target.base ∧ x.slope≤target.slope)
  | op::w,y => decide (frame y target ∧ legal (prev op y) y target op) &&
      reverseCheck target w (prev op y)

private def target (r : Row) : Line := ⟨r.rep,r.stride⟩
def operations (r : Row) := (r.word.toList.map decode).reverse
private def rowOK (r : Row) :=
  decide (2≤r.rep ∧ r.rep<r.stride+2 ∧ 0<r.stride ∧ 7776%r.stride=0) &&
    reverseCheck (target r) (operations r) (target r)
private def fitsRow (n : ℕ) (r : Row) := decide ((n-2)%r.stride+2=r.rep)
private def groupOK (r : ℕ) := (group r).all rowOK &&
  (List.range 18).all fun i => decide (((group r).filter (fitsRow (r+432*i))).length=1)

private theorem chunk0 : ∀ j : Fin 8, groupOK (8*0+j.val+2)=true := by decide +kernel
private theorem chunk1 : ∀ j : Fin 8, groupOK (8*1+j.val+2)=true := by decide +kernel
private theorem chunk2 : ∀ j : Fin 8, groupOK (8*2+j.val+2)=true := by decide +kernel
private theorem chunk3 : ∀ j : Fin 8, groupOK (8*3+j.val+2)=true := by decide +kernel
private theorem chunk4 : ∀ j : Fin 8, groupOK (8*4+j.val+2)=true := by decide +kernel
private theorem chunk5 : ∀ j : Fin 8, groupOK (8*5+j.val+2)=true := by decide +kernel
private theorem chunk6 : ∀ j : Fin 8, groupOK (8*6+j.val+2)=true := by decide +kernel
private theorem chunk7 : ∀ j : Fin 8, groupOK (8*7+j.val+2)=true := by decide +kernel
private theorem chunk8 : ∀ j : Fin 8, groupOK (8*8+j.val+2)=true := by decide +kernel
private theorem chunk9 : ∀ j : Fin 8, groupOK (8*9+j.val+2)=true := by decide +kernel
private theorem chunk10 : ∀ j : Fin 8, groupOK (8*10+j.val+2)=true := by decide +kernel
private theorem chunk11 : ∀ j : Fin 8, groupOK (8*11+j.val+2)=true := by decide +kernel
private theorem chunk12 : ∀ j : Fin 8, groupOK (8*12+j.val+2)=true := by decide +kernel
private theorem chunk13 : ∀ j : Fin 8, groupOK (8*13+j.val+2)=true := by decide +kernel
private theorem chunk14 : ∀ j : Fin 8, groupOK (8*14+j.val+2)=true := by decide +kernel
private theorem chunk15 : ∀ j : Fin 8, groupOK (8*15+j.val+2)=true := by decide +kernel
private theorem chunk16 : ∀ j : Fin 8, groupOK (8*16+j.val+2)=true := by decide +kernel
private theorem chunk17 : ∀ j : Fin 8, groupOK (8*17+j.val+2)=true := by decide +kernel
private theorem chunk18 : ∀ j : Fin 8, groupOK (8*18+j.val+2)=true := by decide +kernel
private theorem chunk19 : ∀ j : Fin 8, groupOK (8*19+j.val+2)=true := by decide +kernel
private theorem chunk20 : ∀ j : Fin 8, groupOK (8*20+j.val+2)=true := by decide +kernel
private theorem chunk21 : ∀ j : Fin 8, groupOK (8*21+j.val+2)=true := by decide +kernel
private theorem chunk22 : ∀ j : Fin 8, groupOK (8*22+j.val+2)=true := by decide +kernel
private theorem chunk23 : ∀ j : Fin 8, groupOK (8*23+j.val+2)=true := by decide +kernel
private theorem chunk24 : ∀ j : Fin 8, groupOK (8*24+j.val+2)=true := by decide +kernel
private theorem chunk25 : ∀ j : Fin 8, groupOK (8*25+j.val+2)=true := by decide +kernel
private theorem chunk26 : ∀ j : Fin 8, groupOK (8*26+j.val+2)=true := by decide +kernel
private theorem chunk27 : ∀ j : Fin 8, groupOK (8*27+j.val+2)=true := by decide +kernel
private theorem chunk28 : ∀ j : Fin 8, groupOK (8*28+j.val+2)=true := by decide +kernel
private theorem chunk29 : ∀ j : Fin 8, groupOK (8*29+j.val+2)=true := by decide +kernel
private theorem chunk30 : ∀ j : Fin 8, groupOK (8*30+j.val+2)=true := by decide +kernel
private theorem chunk31 : ∀ j : Fin 8, groupOK (8*31+j.val+2)=true := by decide +kernel
private theorem chunk32 : ∀ j : Fin 8, groupOK (8*32+j.val+2)=true := by decide +kernel
private theorem chunk33 : ∀ j : Fin 8, groupOK (8*33+j.val+2)=true := by decide +kernel
private theorem chunk34 : ∀ j : Fin 8, groupOK (8*34+j.val+2)=true := by decide +kernel
private theorem chunk35 : ∀ j : Fin 8, groupOK (8*35+j.val+2)=true := by decide +kernel
private theorem chunk36 : ∀ j : Fin 8, groupOK (8*36+j.val+2)=true := by decide +kernel
private theorem chunk37 : ∀ j : Fin 8, groupOK (8*37+j.val+2)=true := by decide +kernel
private theorem chunk38 : ∀ j : Fin 8, groupOK (8*38+j.val+2)=true := by decide +kernel
private theorem chunk39 : ∀ j : Fin 8, groupOK (8*39+j.val+2)=true := by decide +kernel
private theorem chunk40 : ∀ j : Fin 8, groupOK (8*40+j.val+2)=true := by decide +kernel
private theorem chunk41 : ∀ j : Fin 8, groupOK (8*41+j.val+2)=true := by decide +kernel
private theorem chunk42 : ∀ j : Fin 8, groupOK (8*42+j.val+2)=true := by decide +kernel
private theorem chunk43 : ∀ j : Fin 8, groupOK (8*43+j.val+2)=true := by decide +kernel
private theorem chunk44 : ∀ j : Fin 8, groupOK (8*44+j.val+2)=true := by decide +kernel
private theorem chunk45 : ∀ j : Fin 8, groupOK (8*45+j.val+2)=true := by decide +kernel
private theorem chunk46 : ∀ j : Fin 8, groupOK (8*46+j.val+2)=true := by decide +kernel
private theorem chunk47 : ∀ j : Fin 8, groupOK (8*47+j.val+2)=true := by decide +kernel
private theorem chunk48 : ∀ j : Fin 8, groupOK (8*48+j.val+2)=true := by decide +kernel
private theorem chunk49 : ∀ j : Fin 8, groupOK (8*49+j.val+2)=true := by decide +kernel
private theorem chunk50 : ∀ j : Fin 8, groupOK (8*50+j.val+2)=true := by decide +kernel
private theorem chunk51 : ∀ j : Fin 8, groupOK (8*51+j.val+2)=true := by decide +kernel
private theorem chunk52 : ∀ j : Fin 8, groupOK (8*52+j.val+2)=true := by decide +kernel
private theorem chunk53 : ∀ j : Fin 8, groupOK (8*53+j.val+2)=true := by decide +kernel

private theorem chunk_at : (i : ℕ) → i<54 → ∀ j : Fin 8, groupOK (8*i+j.val+2)=true
  | 0, _ => chunk0
  | 1, _ => chunk1
  | 2, _ => chunk2
  | 3, _ => chunk3
  | 4, _ => chunk4
  | 5, _ => chunk5
  | 6, _ => chunk6
  | 7, _ => chunk7
  | 8, _ => chunk8
  | 9, _ => chunk9
  | 10, _ => chunk10
  | 11, _ => chunk11
  | 12, _ => chunk12
  | 13, _ => chunk13
  | 14, _ => chunk14
  | 15, _ => chunk15
  | 16, _ => chunk16
  | 17, _ => chunk17
  | 18, _ => chunk18
  | 19, _ => chunk19
  | 20, _ => chunk20
  | 21, _ => chunk21
  | 22, _ => chunk22
  | 23, _ => chunk23
  | 24, _ => chunk24
  | 25, _ => chunk25
  | 26, _ => chunk26
  | 27, _ => chunk27
  | 28, _ => chunk28
  | 29, _ => chunk29
  | 30, _ => chunk30
  | 31, _ => chunk31
  | 32, _ => chunk32
  | 33, _ => chunk33
  | 34, _ => chunk34
  | 35, _ => chunk35
  | 36, _ => chunk36
  | 37, _ => chunk37
  | 38, _ => chunk38
  | 39, _ => chunk39
  | 40, _ => chunk40
  | 41, _ => chunk41
  | 42, _ => chunk42
  | 43, _ => chunk43
  | 44, _ => chunk44
  | 45, _ => chunk45
  | 46, _ => chunk46
  | 47, _ => chunk47
  | 48, _ => chunk48
  | 49, _ => chunk49
  | 50, _ => chunk50
  | 51, _ => chunk51
  | 52, _ => chunk52
  | 53, _ => chunk53
  | n+54, h => by omega

theorem certificate_at (r : ℕ) (lo : 2≤r) (hi : r<434) : groupOK r=true := by
  let i := (r-2)/8
  let j : Fin 8 := ⟨(r-2)%8,Nat.mod_lt _ (by decide)⟩
  have h := chunk_at i (by dsimp only [i]; omega) j
  rwa [show 8*i+j.val+2=r by dsimp only [i,j]; omega] at h

theorem table_stats : rows.length=442 ∧ (rows.map (fun r => r.word.length)).sum=1997 ∧
    (rows.map (fun r => (r.word.toList.filter (·=='C')).length)).sum=134 := by decide +kernel

theorem correct_base_groups : (List.range 432).all (fun i =>
    (group (i+2)).all (fun r => decide (432∣r.stride ∧ (r.rep-2)%432+2=i+2)))=true := by
  decide +kernel

private theorem row_at (n : ℕ) (large : 2≤n) :
    ∃ r : Row, ∃ t : ℕ, rowOK r=true ∧ (target r).atN t=n := by
  let b := (n-2)%432+2
  let a := (n-2)/432
  let i := a%18
  let z := b+432*i
  have bRange : 2≤b ∧ b<434 := by dsimp only [b]; omega
  have ib : i<18 := Nat.mod_lt _ (by decide)
  have h := certificate_at b bRange.1 bRange.2
  simp only [groupOK,Bool.and_eq_true] at h
  have one := of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr ib))
  change ((group b).filter (fitsRow z)).length=1 at one
  have nonempty : (group b).filter (fitsRow z)≠[] := by intro empty; rw [empty] at one; contradiction
  obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨inG,yes⟩ := List.mem_filter.mp mem
  have ok := List.all_eq_true.mp h.1 r inG
  have guards := ok
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at guards
  obtain ⟨k,period⟩ := Nat.dvd_of_mod_eq_zero guards.1.2.2.2
  have residue : (z-2)%r.stride+2=r.rep := of_decide_eq_true yes
  have zpos : 2≤z := by dsimp only [z]; omega
  have eq := Nat.mod_add_div (z-2) r.stride
  have base : r.rep+r.stride*((z-2)/r.stride)=z := by omega
  have periodN : n=z+7776*(a/18) := by dsimp only [z,b,i,a]; omega
  refine ⟨r,(z-2)/r.stride+k*(a/18),ok,?_⟩
  change r.rep+r.stride*((z-2)/r.stride+k*(a/18))=n
  rw [Nat.mul_add,←Nat.add_assoc,base,←Nat.mul_assoc,←period,←periodN]

private theorem double_at (x y : Line) (h : doubleEq x y) (t : ℕ) : shortcut (y.atN t)=x.atN t := by
  have e : y.atN t=2*x.atN t := by dsimp only [Line.atN]; rw [h.1,h.2]; ring
  rw [e]; simp [shortcut]

private theorem odd_at (x y : Line) (h : oddEq x y) (t : ℕ) : shortcut (x.atN t)=y.atN t := by
  obtain ⟨b,s,m,k⟩ := h
  have cls : x.atN t%2=1 := by simp [Line.atN,Nat.add_mod,Nat.mul_mod,b,s]
  have eq : 2*y.atN t=3*x.atN t+1 := by
    dsimp only [Line.atN]; nlinarith only [m,congrArg (fun n : ℕ => n*t) k]
  rw [shortcut,if_neg (by omega)]; omega

theorem apply_edge (op : Op) (x y target : Line) (t q B : ℕ)
    (guard : legal x y target op) (small : y.atN t≤B)
    (charge : op=.triple → x.atN t<q) (path : Route q B (x.atN t)) : Route q B (y.atN t) := by
  cases op with
  | double => exact Route.backward ((double_at x y guard t).symm ▸ path) small
  | halve =>
    have eq := double_at y x guard t
    exact eq ▸ Route.forward path (eq.symm ▸ small)
  | odd =>
    have eq := odd_at x y guard t
    exact eq ▸ Route.forward path (eq.symm ▸ small)
  | parent => exact Route.backward ((odd_at y x guard t).symm ▸ path) small
  | triple =>
    obtain ⟨b,s,m,k,_⟩ := guard
    have cls : x.atN t%6=1 := by simp [Line.atN,Nat.add_mod,Nat.mul_mod,b,s]
    have eq : y.atN t=3*x.atN t := by dsimp only [Line.atN]; rw [m,k]; ring
    rw [eq] at small ⊢
    exact Route.triple path (charge rfl) cls small
  | invalid => exact False.elim guard

private theorem follow (target : Line) (w : List Op) (y : Line) (t q B : ℕ)
    (check : reverseCheck target w y=true) (limit : 29089*target.atN t<511*q)
    (height : 166940*target.atN t≤171*B)
    (earlier : ∀ s, 0<s → s<target.atN t → Route q B s) : Route q B (y.atN t) := by
  induction w generalizing y with
  | nil =>
    have check := of_decide_eq_true check
    obtain ⟨f,base,slope⟩ := check
    apply earlier
    · dsimp only [Line.atN]; have p := f.1; omega
    · dsimp only [Line.atN]; have h := Nat.mul_le_mul_right t slope; omega
  | cons op tail ih =>
    simp only [reverseCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    have frameBound := cap_at _ _ _ _ check.1.1.2.2 t
    apply apply_edge op _ _ _ t q B check.1.2 (by omega) _ (ih _ check.2)
    intro isC
    subst op
    have lim := cap_at _ _ _ _ check.1.2.2.2.2.2 t
    omega

/-- Both caps are tested recursively, all the way back to 1. -/
theorem sharp_route (q B n : ℕ) (pos : 0<n) (license : 29089*n<511*q)
    (height : 166940*n≤171*B) : Route q B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n=1
    · rw [base]; exact Route.one (by omega)
    obtain ⟨r,t,ok,rep⟩ := row_at n (by omega)
    simp only [rowOK,Bool.and_eq_true] at ok
    rw [←rep]
    exact follow _ _ _ t q B ok.2 (by omega) (by omega)
      (fun s ps smaller => ih s (by omega) ps (by omega) (by omega))

theorem route_good (q B n : ℕ) (prior : CollatzTriplingCertificate.Prior q)
    (h : Route q B n) : Good n := by
  induction h with
  | one => exact good_one
  | forward _ _ ih => exact (shortcut_good _).mp ih
  | backward _ _ ih => exact (shortcut_good _).mpr ih
  | triple _ le cls _ ih => exact prior _ le cls ih

theorem cutoff64 (N : ℕ) (prior : ∀ b, b≤64*N → b%6=1 → Good b → Good (3*b)) : Through N := by
  intro n pos within
  apply route_good (64*N+1) (1024*n) n (fun b small cls => prior b (by omega) cls)
  exact sharp_route _ _ _ pos (by omega) (by omega)

end CollatzCutoff64
