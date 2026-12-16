import LayerSplitting

namespace HalfPlaneLayers

open Finset

noncomputable def completions (n level : ℕ) (available : Finset Cell)
    (remaining : ℕ) : Finset (Finset Cell) := by
  classical
  exact ((frame n).powersetCard remaining).filter (Fits n level available)

theorem mem_completions {n level rem : ℕ} {avail S : Finset Cell} :
    S ∈ completions n level avail rem ↔ S.card = rem ∧ Fits n level avail S := by
  classical
  simp only [completions, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩⟩

theorem completions_zero (n level : ℕ) (available : Finset Cell) :
    (completions n level available 0).card = 1 := by
  have singular : completions n level available 0 = {∅} := by
    ext S
    simp [mem_completions, Fits, card_eq_zero]
    exact fun h => h ▸ by simp
  rw [singular, card_singleton]

def bottomChoices (available : Finset Cell) (rem : ℕ) : Finset (Finset Cell) :=
  available.powerset.filter fun t => 0 < t.card ∧ t.card ≤ rem

private theorem layers_disjoint {level : ℕ} {t u : Finset Cell}
    (ht : ∀ p ∈ t, p.2 = level) (hu : ∀ p ∈ u, level < p.2) : Disjoint t u :=
  disjoint_left.mpr fun p hp hq => (ne_of_lt (hu p hq)) (ht p hp).symm

private theorem union_rows {level : ℕ} {t u : Finset Cell}
    (ht : ∀ p ∈ t, p.2 = level) (hu : ∀ p ∈ u, level < p.2) :
    bottomRow (t ∪ u) level = t ∧ higherRows (t ∪ u) level = u := by
  constructor
  · ext p
    simp only [bottomRow, mem_filter, mem_union]
    constructor
    · rintro ⟨hp | hp, atLevel⟩
      · exact hp
      · exact False.elim ((ne_of_lt (hu p hp)) atLevel.symm)
    · exact fun h => ⟨Or.inl h, ht p h⟩
  · ext p
    simp only [higherRows, mem_filter, mem_union]
    constructor
    · rintro ⟨hp | hp, above⟩
      · exact False.elim ((ne_of_lt above) (ht p hp).symm)
      · exact hp
    · exact fun h => ⟨Or.inr h, hu p h⟩

theorem completions_succ (n level rem : ℕ) (available : Finset Cell)
    (allowed : ∀ p ∈ available, p ∈ frame n ∧ leftHalf p ∧ p.2 = level) :
    (completions n level available (rem + 1)).card =
      ∑ t ∈ bottomChoices available (rem + 1),
        (completions n (level + 1) (children n t) (rem + 1 - t.card)).card := by
  classical
  rw [← Finset.card_sigma]
  refine card_nbij' (fun S => ⟨bottomRow S level, higherRows S level⟩)
    (fun parts => parts.1 ∪ parts.2) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hcard, fit⟩ := mem_completions.mp hS
    obtain ⟨subset, upper, whole⟩ := fits_decompose fit
    have goodBottom : ∀ p ∈ bottomRow S level, p.2 = level := fun p hp => (mem_filter.mp hp).2
    have goodUpper : ∀ p ∈ higherRows S level, level < p.2 := fun p hp => (mem_filter.mp hp).2
    have add : (bottomRow S level).card + (higherRows S level).card = rem + 1 :=
      (card_union_of_disjoint (layers_disjoint goodBottom goodUpper)).symm.trans
        ((congrArg card whole).trans hcard)
    have nonempty : S.Nonempty := card_pos.mp (by omega)
    have positive : 0 < (bottomRow S level).card := card_pos.mpr (bottom_nonempty fit nonempty)
    have choices : bottomRow S level ∈ bottomChoices available (rem + 1) :=
      mem_filter.mpr ⟨mem_powerset.mpr subset, positive, by omega⟩
    have rest : higherRows S level ∈
        completions n (level + 1) (children n (bottomRow S level))
          (rem + 1 - (bottomRow S level).card) :=
      mem_completions.mpr ⟨by omega, upper⟩
    exact mem_sigma.mpr ⟨choices, rest⟩
  · rintro ⟨t,u⟩ hp
    obtain ⟨ht, hu⟩ := mem_sigma.mp hp
    obtain ⟨sub, _, small⟩ := mem_filter.mp ht
    have hsub := mem_powerset.mp sub
    obtain ⟨size, upper⟩ := mem_completions.mp hu
    have goodBottom : ∀ p ∈ t, p ∈ frame n ∧ leftHalf p ∧ p.2 = level :=
      fun p hp => allowed p (hsub hp)
    have separate := layers_disjoint (fun p hp => (goodBottom p hp).2.2)
      (fun p hp => by have h := (upper.2 p hp).2.1; omega)
    refine mem_completions.mpr ⟨?_, fits_join hsub goodBottom upper⟩
    rw [card_union_of_disjoint separate]
    change t.card + u.card = rem + 1
    change u.card = rem + 1 - t.card at size
    change t.card ≤ rem + 1 at small
    omega
  · intro S hS
    exact (fits_decompose (mem_completions.mp hS).2).2.2
  · rintro ⟨t,u⟩ hp
    obtain ⟨ht, hu⟩ := mem_sigma.mp hp
    have sub := mem_powerset.mp (mem_filter.mp ht).1
    have fit := (mem_completions.mp hu).2
    have parts := union_rows (level := level) (fun p hp => (allowed p (sub hp)).2.2)
      (fun p hp => by have h := (fit.2 p hp).2.1; omega)
    simp only
    rw [parts.1, parts.2]

theorem fourCount_eq_completions (n : ℕ) :
    fourCount leftHalf n = (completions n 0 {(0, 0)} (n + 1)).card := by
  classical
  unfold fourCount
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_completions]
  change (S ⊆ frame n ∧ S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, leftHalf p) ↔
    S.card = n + 1 ∧ Fits n 0 {(0, 0)} S
  constructor
  · rintro ⟨inside, size, ⟨root, parent⟩, side⟩
    refine ⟨size, inside, fun p hp => ⟨side p hp, Nat.zero_le _, ?_⟩⟩
    rcases parent p hp with origin | ⟨q,hq,k,hk,shape⟩
    · subst p
      simp
    · have height : p.2 = q.2 + 1 := congrArg Prod.snd shape
      rw [ite_eq_right (by omega)]
      exact ⟨q,hq,k,hk,shape⟩
  · rintro ⟨size, inside, descendants⟩
    have enough : S.Nonempty := card_pos.mp (by omega)
    have row := bottom_nonempty (show Fits n 0 {(0, 0)} S from ⟨inside,descendants⟩) enough
    obtain ⟨p, hp⟩ := row
    obtain ⟨hS, hlevel⟩ := mem_filter.mp hp
    have atRoot := (descendants p hS).2.2
    rw [ite_eq_left hlevel, mem_singleton] at atRoot
    refine ⟨inside, size, ⟨atRoot ▸ hS, ?_⟩, fun q hq => (descendants q hq).1⟩
    intro q hq
    have branch := (descendants q hq).2.2
    by_cases qzero : q.2 = 0
    · exact Or.inl (mem_singleton.mp (by simpa only [ite_eq_left qzero] using branch))
    · exact Or.inr (by simpa only [ite_eq_right qzero] using branch)


end HalfPlaneLayers
