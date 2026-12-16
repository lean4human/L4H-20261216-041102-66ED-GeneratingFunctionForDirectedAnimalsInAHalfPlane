import StripIdentity

namespace HalfPlaneStrip

open Finset

def signedWeight {K : Type} [CommRing K] (t : K) (domain S : Finset ℕ) : K :=
  (-1 : K) ^ S.card * weightContaining t domain S

theorem signed_weight_recurrence {K : Type} [CommRing K] (x t : K) (domain S : Finset ℕ)
    (inside : S ⊆ domain) (ind : Independent S)
    (rel : x * (1+t) = -t) (unit : IsUnit (1+t)) :
    signedWeight t domain S = x ^ S.card * ∑ D ∈ (neighbors domain S).powerset, signedWeight t domain D := by
  have strip := strip_weight_identity t domain S inside ind
  have raised : x ^ S.card * (1+t) ^ S.card = (-1 : K) ^ S.card * t ^ S.card := by
    rw [← mul_pow, rel, ← mul_pow, neg_one_mul]
  apply (unit.pow S.card).mul_left_cancel
  unfold signedWeight
  calc
    _ = (-1 : K) ^ S.card * ((1+t)^S.card * weightContaining t domain S) := by ring
    _ = _ := by rw [strip, ← mul_assoc, ← raised]; ring

theorem weight_empty {K : Type} [CommRing K] (t : K) (domain : Finset ℕ) :
    signedWeight t domain ∅ = partition t domain := by
  simp [signedWeight, weightContaining, partition]

theorem remove_zero_weight {K : Type} [CommRing K] (t : K) (m : ℕ) :
    partition t (range (m+1)) + signedWeight t (range (m+1)) {0} =
      partition t (range m) := by
  have split := sum_filter_add_sum_filter_not (independentSets (m+1)) (0 ∈ ·)
    (fun S => t ^ S.card)
  rw [omit_zero t m] at split
  simp only [partition, signedWeight, weightContaining, card_singleton, pow_one, neg_one_mul,
    singleton_subset_iff]
  change _ + -(∑ S ∈ (independentSets (m+1)).filter (0 ∈ ·), t ^ S.card) = _
  rw [← sub_eq_add_neg]
  change Z t (m+1) - (∑ S ∈ (independentSets (m+1)).filter (0 ∈ ·),
    t ^ S.card) = Z t m
  exact sub_eq_iff_eq_add.mpr (by simpa [Z, add_comm] using split.symm)


end HalfPlaneStrip
