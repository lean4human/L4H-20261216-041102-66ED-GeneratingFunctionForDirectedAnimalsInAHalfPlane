import StripCoordinates

namespace HalfPlaneStrip

open Finset HalfPlaneLayers

theorem sum_over_wave {level : ℕ} {S : Finset Cell}
    (valid : RowValid level S) (f : Finset ℕ → ℕ) :
    (∑ T ∈ S.powerset, f (wave level T)) = ∑ D ∈ (wave level S).powerset, f D := by
  refine sum_nbij' (wave level) (fun D => S.filter (fun p => coordinate level p ∈ D))
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hT))
  · intro D hD
    exact mem_powerset.mpr (filter_subset _ _)
  · intro T hT
    exact filter_preimage_image valid (mem_powerset.mp hT)
  · intro D hD
    exact image_filter_preimage D (mem_powerset.mp hD)
  · intro T hT
    rfl

theorem stripCoeff_zero (domain S : Finset ℕ) :
    stripCoeff domain 0 S = if S = ∅ then 1 else 0 := by
  rw [stripCoeff]
  by_cases emp : S = ∅
  · simp [emp]
  · simp [emp]

theorem start_completion_zero (domain : Finset ℕ) (level : ℕ) (S : Finset Cell)
    (valid : RowValid level S) :
    (∑ T ∈ S.powerset, stripCoeff domain 0 (wave level T)) = 1 := by
  rw [sum_over_wave valid]
  simp_rw [stripCoeff_zero]
  rw [sum_ite_eq']
  simp

theorem layer_series_count (n width fuel level rem : ℕ) (available : Finset Cell)
    (valid : RowValid level available) (rangeBound : level + rem ≤ n + 1)
    (enough : rem ≤ fuel) (wide : 3*n < width) :
    computeLayers n fuel level available rem =
      ∑ T ∈ available.powerset, stripCoeff (range width) rem (wave level T) := by
  induction fuel generalizing level rem available with
  | zero =>
    have hz : rem = 0 := by omega
    subst rem
    rw [start_completion_zero _ _ _ valid]
    rfl
  | succ fuel ih =>
    cases rem with
    | zero =>
      rw [start_completion_zero _ _ _ valid]
      rfl
    | succ rem =>
      rw [computeLayers, bottomChoices, sum_filter]
      apply sum_congr rfl
      intro T ht
      have vt : RowValid level T := fun p hp => valid p ((mem_powerset.mp ht) hp)
      have wc := wave_card vt
      rw [stripCoeff]
      by_cases empty : T = ∅
      · simp [empty, wave]
      · have nonempty := nonempty_iff_ne_empty.mpr empty
        have pos := card_pos.mpr nonempty
        have notEmpty : wave level T ≠ ∅ := by
          intro h
          rw [h, card_empty] at wc
          omega
        simp only [dite_eq_right notEmpty, wc]
        by_cases fits : T.card ≤ rem+1
        · rw [ite_eq_left ⟨pos, fits⟩, ite_eq_left fits]
          have upper : RowValid (level+1) (children n T) := children_rowValid vt
          by_cases final : rem+1 = T.card
          · have zeroTail : rem+1-T.card = 0 := by omega
            rw [zeroTail]
            rw [computeLayers]
            simp_rw [stripCoeff_zero]
            rw [sum_ite_eq']
            simp
          · have nextHeight : level+1 ≤ n := by omega
            rw [ih (level+1) _ _ upper (by omega) (by omega)]
            rw [sum_over_wave upper, neighbors_wave vt nextHeight (by omega)]
        · have noFit : ¬ (0 < T.card ∧ T.card ≤ rem + 1) := fun h => fits h.2
          rw [ite_eq_right noFit, ite_eq_right fits]

theorem strip_at_root (n width : ℕ) (wide : 3*n < width) :
    stripCoeff (range width) (n+1) {0} = fourCount leftHalf n := by
  have valid : RowValid 0 ({(0,0)} : Finset Cell) := by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    simp [leftHalf]
  have h := layer_series_count n width (n+1) 0 (n+1) {(0,0)} valid (by omega) le_rfl wide
  have root : wave 0 ({(0,0)} : Finset Cell) = {0} := by simp [wave, coordinate]
  have two : ({(0,0)} : Finset Cell).powerset = {∅, {(0,0)}} := by
    rw [show ({(0,0)} : Finset Cell) = insert (0,0) ∅ by simp, powerset_insert]
    ext T
    simp
  have empty : wave 0 (∅ : Finset Cell) = ∅ := by simp [wave]
  rw [two, sum_insert (by simp), sum_singleton, empty, root] at h
  have emptyCoeff : stripCoeff (range width) (n+1) ∅ = 0 := by
    rw [stripCoeff]
    simp
  rw [emptyCoeff, zero_add] at h
  change countLayers n = _ at h
  rw [countLayers_eq] at h
  exact h.symm


end HalfPlaneStrip
