import StripAreaBridge
import PowerSeriesBridge

namespace HalfPlaneStrip

open Finset PowerSeries

noncomputable def fullP : PowerSeries ℤ := 1 + X * fourSeries

theorem stripP_coeff (m d : ℕ) (wide : 3*d < m) :
    coeff d (stripP m) = coeff d fullP := by
  unfold stripP fullP
  rw [map_add, map_add]
  congr 1
  cases d with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
    unfold stripSeries
    rw [constantCoeff_mk, stripCoeff_zero]
    simp
  | succ n =>
    rw [coeff_succ_X_mul]
    change coeff (n+1) (PowerSeries.mk (fun j => (stripCoeff (range m) j {0} : ℤ))) =
      coeff n (PowerSeries.mk (fun j => (fourCount leftHalf j : ℤ)))
    rw [coeff_mk, coeff_mk, strip_at_root n m (by omega)]

theorem stripP_trunc (m d : ℕ) (wide : 3*d < m) :
    trunc (d+1) (stripP m) = trunc (d+1) fullP := by
  ext k
  rw [coeff_trunc, coeff_trunc]
  split
  next within =>
    rw [stripP_coeff m k (by omega)]
  next outside => rfl

theorem trunc_mul_congr {n : ℕ} {a a' b b' : PowerSeries ℤ}
    (ha : trunc n a = trunc n a') (hb : trunc n b = trunc n b') :
    trunc n (a*b) = trunc n (a'*b') := by
  rw [← trunc_trunc_mul_trunc a b, ← trunc_trunc_mul_trunc a' b', ha, hb]

theorem full_P_polynomial :
    (1+X) * (fullP - 1) = X * (fullP ^ 2 - fullP ^ 3 + fullP ^ 4) := by
  ext d
  let m := 3*d
  have p4 := stripP_trunc (m+4) d (by dsimp [m]; omega)
  have p3 := stripP_trunc (m+3) d (by dsimp [m]; omega)
  have p2 := stripP_trunc (m+2) d (by dsimp [m]; omega)
  have p1 := stripP_trunc (m+1) d (by dsimp [m]; omega)
  have a := trunc_mul_congr p4 p3
  have b := trunc_mul_congr a p2
  have c := trunc_mul_congr b p1
  have left : trunc (d+1) ((1+X) * (stripP (m+4)-1)) =
      trunc (d+1) ((1+X) * (fullP-1)) := by
    apply trunc_mul_congr rfl
    rw [map_sub, map_sub, p4]
  have right : trunc (d+1) (X * (stripP (m+4)*stripP (m+3) -
      stripP (m+4)*stripP (m+3)*stripP (m+2) +
      stripP (m+4)*stripP (m+3)*stripP (m+2)*stripP (m+1))) =
      trunc (d+1) (X * (fullP^2-fullP^3+fullP^4)) := by
    apply trunc_mul_congr rfl
    rw [map_add, map_add, map_sub, map_sub, a, b, c]
    simp only [pow_succ, pow_zero, one_mul]
  have h := congrArg (trunc (d+1)) (strip_P_recurrence m)
  rw [left, right] at h
  have same := congrArg (fun p : Polynomial ℤ => p.coeff d) h
  simpa only [coeff_trunc, ite_eq_left (Nat.lt_succ_self d)] using same

theorem full_P_quintic : fullP^2 = 1 + X + X*fullP^5 := by
  linear_combination (fullP+1) * full_P_polynomial

end HalfPlaneStrip
