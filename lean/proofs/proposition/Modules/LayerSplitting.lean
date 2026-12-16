import Target

namespace HalfPlaneLayers

open Finset

abbrev Cell := ℕ × ℕ

def frame (n : ℕ) : Finset Cell :=
  range (3 * n + 1) ×ˢ range (n + 1)

private instance leftHalfDecidable (p : Cell) : Decidable (leftHalf p) :=
  inferInstanceAs (Decidable (2 * p.1 ≤ 3 * p.2))

def children (n : ℕ) (bottom : Finset Cell) : Finset Cell :=
  bottom.biUnion fun p =>
    ((range 4).image fun k => (p.1 + k, p.2 + 1)).filter
      (fun q => q ∈ frame n ∧ leftHalf q)

theorem mem_children {n : ℕ} {bottom : Finset Cell} {p : Cell} :
    p ∈ children n bottom ↔
      p ∈ frame n ∧ leftHalf p ∧
        ∃ q ∈ bottom, ∃ k : ℕ, k ≤ 3 ∧ p = (q.1 + k, q.2 + 1) := by
  simp only [children, mem_biUnion, mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨q, hq, ⟨k, hk, rfl⟩, hFrame, hSide⟩
    exact ⟨hFrame, hSide, q, hq, k, by omega, rfl⟩
  · rintro ⟨hFrame, hSide, q, hq, k, hk, rfl⟩
    exact ⟨q, hq, ⟨k, by omega, rfl⟩, hFrame, hSide⟩

def Fits (n level : ℕ) (available S : Finset Cell) : Prop :=
  S ⊆ frame n ∧
    ∀ p ∈ S, leftHalf p ∧ level ≤ p.2 ∧
      (if p.2 = level then p ∈ available
       else ∃ q ∈ S, ∃ k : ℕ, k ≤ 3 ∧ p = (q.1 + k, q.2 + 1))

def bottomRow (S : Finset Cell) (level : ℕ) : Finset Cell :=
  S.filter fun p => p.2 = level

def higherRows (S : Finset Cell) (level : ℕ) : Finset Cell :=
  S.filter fun p => level < p.2

theorem fits_decompose {n level : ℕ} {available S : Finset Cell}
    (h : Fits n level available S) :
    bottomRow S level ⊆ available ∧
    Fits n (level + 1) (children n (bottomRow S level)) (higherRows S level) ∧
    bottomRow S level ∪ higherRows S level = S := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨hS, hlevel⟩ := mem_filter.mp hp
    simpa only [ite_eq_left hlevel] using (h.2 p hS).2.2
  · exact (filter_subset _ _).trans h.1
  · intro p hp
    obtain ⟨hS, hgt⟩ := mem_filter.mp hp
    have facts := h.2 p hS
    have notSame : p.2 ≠ level := by omega
    rw [ite_eq_right notSame] at facts
    obtain ⟨q, hq, k, hk, shape⟩ := facts.2.2
    have heights : p.2 = q.2 + 1 := congrArg Prod.snd shape
    refine ⟨facts.1, by omega, ?_⟩
    split
    next firstAbove =>
      exact mem_children.mpr ⟨h.1 hS, facts.1, q, mem_filter.mpr ⟨hq, by omega⟩, k, hk, shape⟩
    next later =>
      exact ⟨q, mem_filter.mpr ⟨hq, by omega⟩, k, hk, shape⟩
  · ext p
    simp only [bottomRow, higherRows, mem_union, mem_filter]
    constructor
    · rintro (hp | hp) <;> exact hp.1
    · intro hp
      have hle := (h.2 p hp).2.1
      by_cases he : p.2 = level
      · exact Or.inl ⟨hp, he⟩
      · exact Or.inr ⟨hp, by omega⟩

theorem fits_join {n level : ℕ} {available bottom upper : Finset Cell}
    (allowed : bottom ⊆ available)
    (validBottom : ∀ p ∈ bottom, p ∈ frame n ∧ leftHalf p ∧ p.2 = level)
    (validUpper : Fits n (level + 1) (children n bottom) upper) :
    Fits n level available (bottom ∪ upper) := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (validBottom p hp).1
    · exact validUpper.1 hp
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨_, side, layer⟩ := validBottom p hp
      exact ⟨side, by omega, by simpa only [layer, ite_true] using allowed hp⟩
    · obtain ⟨side, hge, parent⟩ := validUpper.2 p hp
      have current : p.2 ≠ level := by omega
      refine ⟨side, by omega, ?_⟩
      rw [ite_eq_right current]
      by_cases next : p.2 = level + 1
      · rw [ite_eq_left next] at parent
        obtain ⟨_, _, q, hq, k, hk, shape⟩ := mem_children.mp parent
        exact ⟨q, mem_union_left _ hq, k, hk, shape⟩
      · rw [ite_eq_right next] at parent
        obtain ⟨q, hq, k, hk, shape⟩ := parent
        exact ⟨q, mem_union_right _ hq, k, hk, shape⟩

theorem bottom_nonempty {n level : ℕ} {available S : Finset Cell}
    (fit : Fits n level available S) (nonempty : S.Nonempty) :
    (bottomRow S level).Nonempty := by
  obtain ⟨p, hp, least⟩ := exists_min_image S Prod.snd nonempty
  have properties := fit.2 p hp
  refine ⟨p, mem_filter.mpr ⟨hp, ?_⟩⟩
  by_contra different
  have parent := properties.2.2
  rw [ite_eq_right different] at parent
  obtain ⟨q, hq, k, hk, shape⟩ := parent
  have height : p.2 = q.2 + 1 := congrArg Prod.snd shape
  exact (by omega : ¬ p.2 ≤ q.2) (least q hq)


end HalfPlaneLayers
