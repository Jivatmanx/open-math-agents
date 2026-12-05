import CollatzRiseExceptions
import CollatzRiseRowTable
import CollatzFirstCrossing
import CollatzUnitWords

/-! The full J=e-6 band in the Mersenne rise-height box, with strict
smaller-cofactor licenses. All induction steps use only numerical hypotheses. -/
namespace CollatzRiseHeightBand
open CollatzStrongInduction CollatzMersenneHeight CollatzRiseRoutes CollatzExactDepth
open CollatzFirstCrossing CollatzBalancedDeadline CollatzPostRise CollatzNormalizedCatalogue
set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem word_room (e n q : ℕ) (big : 9≤e) (qform : 3*q+1=2^e)
    (s : 32*(n+1)≤q) : 1024*n≤3^e-1 := by
  have a : 2^e=512*2^(e-9) := by rw [show 512=(2:ℕ)^9 by decide,←pow_add,show 9+(e-9)=e by omega]
  have b : 3^e=19683*3^(e-9) := by rw [show 19683=(3:ℕ)^9 by decide,←pow_add,show 9+(e-9)=e by omega]
  have le := Nat.pow_le_pow_left (by decide : 2≤3) (e-9)
  omega

theorem unit_route (e q n : ℕ) (big : 9≤e) (qform : 3*q+1=2^e)
    (p : 0<n) (tag : n%3≠0) (fee : 32*(n+1)≤q) : Route q (3^e-1) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have cap := word_room e n q big qform fee
    by_cases root : n=1
    · subst n; exact Route.one (by omega)
    have earlier (s : ℕ) (pos : 0<s) (sm : s<n) (u : s%3≠0) :=
      ih s sm pos u (by omega)
    by_cases holes : n%1296=511 ∨ n%3888=2239
    · exact CollatzRiseExceptions.exception_route e q n qform fee (by omega) (by omega) earlier
    · have v := CollatzRiseRowTable.s1_2 (n-2) q (3^e-1)
      rw [show 2+1*(n-2)=n by omega] at v
      exact v p tag (by omega) (by omega) cap earlier

theorem through_predecessor_bound (e q n : ℕ) (big : 8≤e) (ev : e%2=0)
    (qform : 3*q+1=2^e) (p : 0<n) (tag : n%3≠0) (size : n≤4*((q+127)/128)-3) :
    Route q (3^e-1) n := by
  by_cases eight : e=8
  · subst e
    have q85 : q=85 := by norm_num at qform; omega
    subst q
    have n1 : n=1 := by norm_num at size; omega
    subst n; exact Route.one (by decide)
  have form := cutoff_formula e q big ev qform
  have rep : 2^e=128*2^(e-7) := by rw [show 128=(2:ℕ)^7 by decide,←pow_add,show 7+(e-7)=e by omega]
  exact unit_route e q n (by omega) qform p tag (by omega)

theorem predecessor (e q P Y : ℕ) (big : 8≤e) (ev : e%2=0) (qform : 3*q+1=2^e)
    (positive : 0<P) (unit : P%3≠0) (odd : P%2=1) (eq : 2*Y=3*P+1)
    (band : Y≤6*((q+127)/128)-4) :
    Route q (3^e-1) P ∧ Route q (3^e-1) Y ∧
      (CollatzTriplingCertificate.Prior q → Good Y) := by
  have bound : P≤4*((q+127)/128)-3 := by omega
  have route := through_predecessor_bound e q P big ev qform positive unit bound
  have st : shortcut P=Y := by rw [shortcut,if_neg (by omega)]; omega
  have small : P<2^e := by omega
  have top := early_stays e 1 P small (by omega) 1 (le_refl _)
  change shortcut P≤3^e-1 at top
  have ry : Route q (3^e-1) Y := st ▸ Route.forward route top
  exact ⟨route,ry,fun prior => CollatzCutoff64.route_good _ _ _ prior ry⟩

theorem actual (e q A C t x : ℕ) (big : 8≤e) (ev : e%2=0) (qform : 3*q+1=2^e)
    (p : 0<x) (unit : x%3≠0) (before : ¬Cross A C t x) (after : Cross A C (t+1) x)
    (J : A+2*oddCount (t+1) x-(C+(t+1))=e-6) :
    Route q (3^e-1) (landing (t+1) x) ∧ (CollatzTriplingCertificate.Prior q → Good x) := by
  obtain ⟨od,st,res,_,_,hi,_⟩ := crossing_step A C t x p before after
  rw [J] at hi
  have form := cutoff_formula e q big ev qform
  have db : 2^(e-6)=2*2^(e-7) := by rw [show e-6=1+(e-7) by omega,pow_add]; rfl
  have got := predecessor e q (landing t x) (landing (t+1) x) big ev qform
    (CollatzLateBase.land_pos t p) (CollatzUnitWords.crossing_unit t x unit) od st (by omega)
  exact ⟨got.2.1,fun prior => (landing_good _ _).mpr (got.2.2 prior)⟩

theorem family (H C t : ℕ) (large : 1≤H) (prior : CollatzTriplingCertificate.Prior (Q H)) :
    let K := 3^H+1
    let x := X K
    ¬Cross (4*K) C t x → Cross (4*K) C (t+1) x →
    4*K+2*oddCount (t+1) x-(C+(t+1))=E H-6 →
    Route (Q H) (3^(E H)-1) (landing (t+1) x) ∧ Good (mers (E H)) := by
  intro K x before after level
  have ek : E H=2*K := by dsimp only [E,K]; omega
  have pe : 2^(E H)=4^K := by rw [ek,pow_mul]; rfl
  have mod := (by decide : 4 ≡ 1 [MOD 3]).pow K
  change 4^K%3=1^K%3 at mod
  rw [one_pow] at mod
  have positive : 0<2^(E H) := by positivity
  have qf : 3*Q H+1=2^(E H) := by dsimp only [Q,mers]; omega
  have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) large
  have ut := CollatzUnitWords.normalized_unit K (by dsimp only [K]; omega)
  have z := actual (E H) (Q H) (4*K) C t x (by dsimp only [E]; norm_num at h3; omega)
    (by omega) qf (by dsimp only [x]; omega) (by dsimp only [x]; omega) before after level
  have endp := normal_arrival K
  rw [←ek] at endp
  refine ⟨z.1,(landing_good (E H+3) (mers (E H))).mpr ?_⟩
  rw [endp]
  exact z.2 prior

end CollatzRiseHeightBand
