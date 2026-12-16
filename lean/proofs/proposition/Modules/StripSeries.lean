import StripSeriesUniqueness

namespace HalfPlaneStrip

open Finset PowerSeries

def stripCoeff (domain : Finset ℕ) (area : ℕ) (source : Finset ℕ) : ℕ :=
  if empty : source = ∅ then
    if area = 0 then 1 else 0
  else if source.card ≤ area then
    have _positive : 0 < source.card := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    ∑ D ∈ (neighbors domain source).powerset, stripCoeff domain (area - source.card) D
  else 0
termination_by area
decreasing_by omega

noncomputable def stripSeries (domain source : Finset ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (stripCoeff domain n source : ℤ))

theorem strip_series_empty (domain : Finset ℕ) : stripSeries domain ∅ = 1 := by
  ext n
  rw [stripSeries, coeff_mk, stripCoeff, coeff_one]
  by_cases h : n = 0 <;> simp [h]

theorem strip_series_recurrence (domain S : Finset ℕ) (nonempty : S.Nonempty) :
    stripSeries domain S = X ^ S.card * ∑ D ∈ (neighbors domain S).powerset, stripSeries domain D := by
  ext n
  rw [stripSeries, coeff_mk, coeff_X_pow_mul', stripCoeff]
  simp only [nonempty_iff_ne_empty.mp nonempty, dite_false]
  by_cases large : S.card ≤ n
  · simp [large, stripSeries]
  · simp [large]


end HalfPlaneStrip
