import StripSeries

namespace HalfPlaneStrip

open Finset PowerSeries

noncomputable def fugacity : PowerSeries ℤ :=
  -X * invOfUnit (1 + X) 1

theorem fugacity_relation :
    (X : PowerSeries ℤ) * (1 + fugacity) = -fugacity := by
  have unit : (1 + X : PowerSeries ℤ) * invOfUnit (1 + X) 1 = 1 :=
    mul_invOfUnit _ _ (by simp)
  unfold fugacity
  linear_combination -X * unit

theorem one_add_fugacity_unit : IsUnit (1 + fugacity) := by
  rw [isUnit_iff_constantCoeff]
  simp [fugacity]

theorem strip_series_signed (domain S : Finset ℕ)
    (inside : S ⊆ domain) (parity : SameParity S) :
    stripSeries domain S * partition fugacity domain = signedWeight fugacity domain S := by
  apply parity_recurrence_unique domain
    (fun T => stripSeries domain T * partition fugacity domain) (signedWeight fugacity domain)
    _ _ _ S inside parity
  · rw [strip_series_empty, one_mul, weight_empty]
  · intro T _ _ nonempty
    rw [strip_series_recurrence domain T nonempty, mul_assoc, sum_mul]
  · intro T sub same _
    exact signed_weight_recurrence X fugacity domain T sub same.independent
      fugacity_relation one_add_fugacity_unit

theorem strip_partition_ratio (m : ℕ) :
    (1 + stripSeries (range (m+1)) {0}) * Z fugacity (m+1) = Z fugacity m := by
  have source : ({0} : Finset ℕ) ⊆ range (m+1) := by simp
  have parity : SameParity ({0} : Finset ℕ) := by
    simp [SameParity]
  have relation := strip_series_signed (range (m+1)) {0} source parity
  rw [add_mul, one_mul]
  change partition fugacity (range (m+1)) +
      stripSeries (range (m+1)) {0} * partition fugacity (range (m+1)) =
      partition fugacity (range m)
  rw [relation]
  exact remove_zero_weight fugacity m


end HalfPlaneStrip
