import StripIndependent

namespace HalfPlaneStrip

open Finset

def starts (width : ℕ) : Finset (Finset ℕ) :=
  (independentSets width).filter (0 ∈ ·)

theorem mem_starts {width : ℕ} {S : Finset ℕ} :
    S ∈ starts width ↔ S ∈ independentSets width ∧ 0 ∈ S :=
  mem_filter

theorem avoids_one_three {width : ℕ} {S : Finset ℕ} (h : S ∈ starts width) :
    1 ∉ S ∧ 3 ∉ S := by
  have hs := mem_starts.mp h
  have independent := (mem_sets.mp hs.1).2
  refine ⟨fun one => (independent 0 hs.2 1 one).1 rfl,
    fun three => (independent 0 hs.2 3 three).2 rfl⟩

theorem not_zero_shift {k : ℕ} {S : Finset ℕ} (positive : 0 < k) :
    0 ∉ shift k S := by
  intro hz
  obtain ⟨x, hx, e⟩ := mem_shift.mp hz
  omega

theorem insert_zero_independent {S : Finset ℕ} (ind : Independent S)
    (hh : 1 ∉ S ∧ 3 ∉ S) : Independent (insert 0 S) := by
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · norm_num
    · refine ⟨?_, ?_⟩
      · intro e
        have bOne : b = 1 := by omega
        exact hh.1 (bOne ▸ hb)
      · intro e
        have bThree : b = 3 := by omega
        exact hh.2 (bThree ▸ hb)
  · rcases mem_insert.mp hb with rfl | hb
    · omega
    · exact ind a ha b hb

theorem insert_zero_starts {width k : ℕ} {S : Finset ℕ} (positive : 0 < k)
    (h : S ∈ independentSets width) (hh : 1 ∉ shift k S ∧ 3 ∉ shift k S) :
    insert 0 (shift k S) ∈ starts (width+k) := by
  have shifted := mem_sets.mp (shift_sets (k := k) h)
  refine mem_starts.mpr ⟨mem_sets.mpr ⟨?_, insert_zero_independent shifted.2 hh⟩, mem_insert_self _ _⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact mem_range.mpr (by omega)
  · exact shifted.1 ha

theorem shift_four_avoids {S : Finset ℕ} :
    1 ∉ shift 4 S ∧ 3 ∉ shift 4 S := by
  constructor <;> intro h <;> obtain ⟨x,hx,e⟩ := mem_shift.mp h <;> omega

theorem shift_two_avoids {width : ℕ} {S : Finset ℕ} (h : S ∈ starts width) :
    1 ∉ shift 2 S ∧ 3 ∉ shift 2 S := by
  constructor
  · intro found
    obtain ⟨x,hx,e⟩ := mem_shift.mp found
    omega
  · intro found
    obtain ⟨x,hx,e⟩ := mem_shift.mp found
    have ex : x = 1 := by omega
    exact (avoids_one_three h).1 (ex ▸ hx)

theorem erase_valid {width : ℕ} {S : Finset ℕ} (h : S ∈ independentSets width) :
    S.erase 0 ∈ independentSets width := by
  obtain ⟨bounds, ind⟩ := mem_sets.mp h
  exact mem_sets.mpr ⟨(erase_subset _ _).trans bounds,
    fun a ha b hb => ind a ((erase_subset _ _) ha) b ((erase_subset _ _) hb)⟩

theorem unshift_insert (k : ℕ) (S : Finset ℕ) (positive : 0 < k) :
    unshift k ((insert 0 (shift k S)).erase 0) = S := by
  rw [erase_insert (not_zero_shift positive), unshift_shift]

theorem insert_unshift {S : Finset ℕ} {k : ℕ} (origin : 0 ∈ S)
    (bounds : ∀ x ∈ S.erase 0, k ≤ x) :
    insert 0 (shift k (unshift k (S.erase 0))) = S := by
  rw [shift_unshift _ _ bounds, insert_erase origin]

theorem weighted_starts_off_two {K : Type} [CommRing K] (t : K) (m : ℕ) :
    (∑ S ∈ (starts (m+4)).filter (2 ∉ ·), t ^ S.card) = t * Z t m := by
  have bound {S : Finset ℕ} (h : S ∈ (starts (m+4)).filter (2 ∉ ·)) :
      ∀ x ∈ S.erase 0, 4 ≤ x := by
    intro x hx
    obtain ⟨valid, noTwo⟩ := mem_filter.mp h
    obtain ⟨noOne, noThree⟩ := avoids_one_three valid
    obtain ⟨noZero, member⟩ := mem_erase.mp hx
    by_contra! tooSmall
    interval_cases x <;> contradiction
  unfold Z
  rw [Finset.mul_sum]
  refine sum_nbij' (fun S => unshift 4 (S.erase 0))
    (fun T => insert 0 (shift 4 T)) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    exact unshift_sets (erase_valid (mem_starts.mp (mem_filter.mp hs).1).1) (bound hs)
  · intro T ht
    refine mem_filter.mpr ⟨insert_zero_starts (by omega : 0 < 4) ht shift_four_avoids, ?_⟩
    intro bad
    rcases mem_insert.mp bad with he | inside
    · omega
    · obtain ⟨y,_,he⟩ := mem_shift.mp inside
      omega
  · intro S hs
    exact insert_unshift (mem_starts.mp (mem_filter.mp hs).1).2 (bound hs)
  · intro T ht
    exact unshift_insert 4 T (by omega)
  · intro S hs
    have inv := congrArg card (insert_unshift (mem_starts.mp (mem_filter.mp hs).1).2 (bound hs))
    rw [card_insert_of_notMem (not_zero_shift (by omega : 0 < 4)), card_shift] at inv
    rw [← inv, pow_succ']

theorem weighted_starts_on_two {K : Type} [CommRing K] (t : K) (m : ℕ) :
    (∑ S ∈ (starts (m+4)).filter (2 ∈ ·), t ^ S.card) =
      t * ∑ T ∈ starts (m+2), t ^ T.card := by
  have bound {S : Finset ℕ} (h : S ∈ (starts (m+4)).filter (2 ∈ ·)) :
      ∀ x ∈ S.erase 0, 2 ≤ x := by
    intro x hx
    have noOne := (avoids_one_three (mem_filter.mp h).1).1
    obtain ⟨noZero, member⟩ := mem_erase.mp hx
    by_contra! tooSmall
    interval_cases x <;> contradiction
  rw [Finset.mul_sum]
  refine sum_nbij' (fun S => unshift 2 (S.erase 0))
    (fun T => insert 0 (shift 2 T)) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨start, two⟩ := mem_filter.mp hs
    have hwidth : m+4 = (m+2)+2 := by omega
    have actual := erase_valid (mem_starts.mp start).1
    rw [hwidth] at actual
    refine mem_starts.mpr ⟨unshift_sets actual (bound hs), ?_⟩
    exact mem_unshift.mpr ⟨2,mem_erase.mpr ⟨by omega,two⟩,rfl⟩
  · intro T ht
    refine mem_filter.mpr ⟨?_, mem_insert_of_mem (mem_shift.mpr ⟨0,(mem_starts.mp ht).2,rfl⟩)⟩
    have h := insert_zero_starts (by omega : 0 < 2) (mem_starts.mp ht).1 (shift_two_avoids ht)
    simpa only [Nat.add_assoc] using h
  · intro S hs
    exact insert_unshift (mem_starts.mp (mem_filter.mp hs).1).2 (bound hs)
  · intro T ht
    exact unshift_insert 2 T (by omega)
  · intro S hs
    have inv := congrArg card (insert_unshift (mem_starts.mp (mem_filter.mp hs).1).2 (bound hs))
    rw [card_insert_of_notMem (not_zero_shift (by omega : 0 < 2)), card_shift] at inv
    rw [← inv, pow_succ']

theorem starts_weight {K : Type} [CommRing K] (t : K) (m : ℕ) :
    (∑ S ∈ starts (m+1), t ^ S.card) = Z t (m+1) - Z t m := by
  have split := sum_filter_add_sum_filter_not (independentSets (m+1)) (0 ∈ ·)
    (fun S => t ^ S.card)
  change (∑ S ∈ starts (m+1), t ^ S.card) +
    (∑ S ∈ (independentSets (m+1)).filter (0 ∉ ·), t ^ S.card) = Z t (m+1) at split
  rw [omit_zero] at split
  exact eq_sub_of_add_eq split

theorem width_recurrence {K : Type} [CommRing K] (t : K) (m : ℕ) :
    Z t (m+4) = Z t (m+3) + t * Z t (m+2) - t * Z t (m+1) + t * Z t m := by
  have split := sum_filter_add_sum_filter_not (starts (m+4)) (2 ∈ ·) (fun S => t ^ S.card)
  rw [weighted_starts_on_two, weighted_starts_off_two] at split
  rw [show m+4 = (m+3)+1 by omega, starts_weight] at split
  rw [show m+2 = (m+1)+1 by omega, starts_weight] at split
  rw [show (m + 1) + 1 = m + 2 by omega] at split
  linear_combination -split


end HalfPlaneStrip
