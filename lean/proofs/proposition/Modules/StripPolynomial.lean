import StripRatio

namespace HalfPlaneStrip

open Finset PowerSeries

noncomputable def stripP (m : ℕ) : PowerSeries ℤ := 1 + stripSeries (range m) {0}

theorem fugacity_at_zero : constantCoeff fugacity = 0 := by simp [fugacity]

theorem partition_at_zero (m : ℕ) : constantCoeff (Z fugacity m) = 1 := by
  unfold Z
  rw [map_sum]
  simp_rw [map_pow, fugacity_at_zero, zero_pow_eq, card_eq_zero]
  rw [sum_ite_eq']
  simp [mem_sets, Independent]

theorem strip_P_recurrence (m : ℕ) :
    (1+X) * (stripP (m+4) - 1) =
      X * (stripP (m+4) * stripP (m+3) -
        stripP (m+4) * stripP (m+3) * stripP (m+2) +
        stripP (m+4) * stripP (m+3) * stripP (m+2) * stripP (m+1)) := by
  let Z' := Z fugacity
  have ratio (k : ℕ) : stripP (k+1) * Z' (k+1) = Z' k := strip_partition_ratio k
  have unit : IsUnit (Z' (m+4)) := by
    rw [isUnit_iff_constantCoeff]
    simp [Z', partition_at_zero]
  apply unit.mul_right_cancel
  have h4 := ratio (m+3)
  have h3 := ratio (m+2)
  have h2 := ratio (m+1)
  have h1 := ratio m
  have rel := width_recurrence fugacity m
  have xrel : (1+X) * fugacity = -(X : PowerSeries ℤ) := by
    have h := fugacity_relation
    linear_combination h
  have telescope (P Q Z W : PowerSeries ℤ) (h : P * Z = W) :
      (P * Q) * Z = Q * W := by rw [← h]; ring
  change stripP (m+4) * Z' (m+4) = Z' (m+3) at h4
  change stripP (m+3) * Z' (m+3) = Z' (m+2) at h3
  change stripP (m+2) * Z' (m+2) = Z' (m+1) at h2
  change stripP (m+1) * Z' (m+1) = Z' m at h1
  have p2 : (stripP (m+4) * stripP (m+3)) * Z' (m+4) = Z' (m+2) :=
    (telescope _ _ _ _ h4).trans h3
  have p3 : (stripP (m+4) * stripP (m+3) * stripP (m+2)) * Z' (m+4) = Z' (m+1) :=
    (telescope _ _ _ _ p2).trans h2
  have p4 : (stripP (m+4) * stripP (m+3) * stripP (m+2) * stripP (m+1)) * Z' (m+4) = Z' m :=
    (telescope _ _ _ _ p3).trans h1
  have left :
      ((1+X) * (stripP (m+4) - 1)) * Z' (m+4) =
        (1+X) * (Z' (m+3) - Z' (m+4)) := by
    rw [mul_assoc, sub_mul, one_mul, h4]
  have right :
      (X * (stripP (m+4) * stripP (m+3) -
        stripP (m+4) * stripP (m+3) * stripP (m+2) +
        stripP (m+4) * stripP (m+3) * stripP (m+2) * stripP (m+1))) * Z' (m+4) =
        X * (Z' (m+2) - Z' (m+1) + Z' m) := by
    rw [mul_assoc, add_mul, sub_mul, p2, p3, p4]
  rw [left, right]
  change Z' (m+4) = Z' (m+3) + fugacity * Z' (m+2) -
    fugacity * Z' (m+1) + fugacity * Z' m at rel
  linear_combination -(1+X) * rel - (Z' (m+2) - Z' (m+1) + Z' m) * xrel


end HalfPlaneStrip
