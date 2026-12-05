import UnitWordCover.Part00
import UnitWordCover.Part01
import UnitWordCover.Part02
import UnitWordCover.Part03
import UnitWordCover.Part04
import UnitWordCover.Part05
import UnitWordCover.Part06
import UnitWordCover.Part07

namespace CollatzUnitWordTable
open CollatzUnitWords
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

private theorem s3_2 : Covers 2 3 := two 2 3 s6_2 s6_5
private theorem s25509168_14438383 : Covers 14438383 25509168 := three 14438383 25509168 s76527504_14438383 s76527504_39947551 s76527504_65456719
private theorem s8503056_5935327 : Covers 5935327 8503056 := three 5935327 8503056 s25509168_5935327 s25509168_14438383 s25509168_22941439
private theorem s2834352_266623 : Covers 266623 2834352 := three 266623 2834352 s8503056_266623 s8503056_3100975 s8503056_5935327
private theorem s944784_266623 : Covers 266623 944784 := three 266623 944784 s2834352_266623 s2834352_1211407 s2834352_2156191
private theorem s314928_266623 : Covers 266623 314928 := three 266623 314928 s944784_266623 s944784_581551 s944784_896479
private theorem s104976_56671 : Covers 56671 104976 := three 56671 104976 s314928_56671 s314928_161647 s314928_266623
private theorem s34992_21679 : Covers 21679 34992 := three 21679 34992 s104976_21679 s104976_56671 s104976_91663
private theorem s11664_10015 : Covers 10015 11664 := three 10015 11664 s34992_10015 s34992_21679 s34992_33343
private theorem s3888_2239 : Covers 2239 3888 := three 2239 3888 s11664_2239 s11664_6127 s11664_10015
private theorem s1296_943 : Covers 943 1296 := three 943 1296 s3888_943 s3888_2239 s3888_3535
private theorem s432_79 : Covers 79 432 := three 79 432 s1296_79 s1296_511 s1296_943
private theorem s144_79 : Covers 79 144 := three 79 144 s432_79 s432_223 s432_367
private theorem s72_7 : Covers 7 72 := two 7 72 s144_7 s144_79
private theorem s36_7 : Covers 7 36 := two 7 36 s72_7 s72_43
private theorem s12_7 : Covers 7 12 := three 7 12 s36_7 s36_19 s36_31
private theorem s6_7 : Covers 7 6 := two 7 6 s12_7 s12_13
private theorem s3_4 : Covers 4 3 := two 4 3 s6_4 s6_7
theorem s1_2 : Covers 2 1 := three 2 1 s3_2 s3_3 s3_4

theorem unit_route (n q B : ℕ) (pos : 0<n) (unit : n%3≠0) (fee : 36*n+31<q) (cap : 1297*n≤B) :
    CollatzMersenneHeight.Route q B n := route_of_cover s1_2 n q B pos unit fee cap

theorem lower_band (q P Y : ℕ) (pos : 0<P) (unit : P%3≠0) (odd : P%2=1)
    (eq : 2*Y=3*P+1) (fee : 24*Y+19<q) :
    (∀ n, 0<n → n≤P → n%3≠0 → CollatzMersenneHeight.Route q (1024*Y) n) ∧
    CollatzMersenneHeight.Route q (1024*Y) Y ∧
    (CollatzTriplingCertificate.Prior q → CollatzStrongInduction.Good Y) := by
  have small (n : ℕ) (p : 0<n) (le : n≤P) (u : n%3≠0) :=
    unit_route n q (1024*Y) p u (by omega) (by omega)
  have edge : CollatzStrongInduction.shortcut P=Y := by
    rw [CollatzStrongInduction.shortcut,if_neg (by omega)]; omega
  have route := CollatzMersenneHeight.Route.forward (small P pos (by omega) unit)
    (by rw [edge]; omega : CollatzStrongInduction.shortcut P≤1024*Y)
  rw [edge] at route
  exact ⟨small,route,fun prior => CollatzCutoff64.route_good _ _ _ prior route⟩

end CollatzUnitWordTable
