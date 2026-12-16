import LayerCounting

namespace HalfPlaneLayers

open Finset

def computeLayers (n : ℕ) : ℕ → ℕ → Finset Cell → ℕ → ℕ
  | _, _, _, 0 => 1
  | 0, _, _, _ + 1 => 0
  | fuel + 1, level, available, rem + 1 =>
    ∑ t ∈ bottomChoices available (rem + 1),
      computeLayers n fuel (level + 1) (children n t) (rem + 1 - t.card)

theorem available_children {n level : ℕ} {t : Finset Cell}
    (h : ∀ p ∈ t, p.2 = level) :
    ∀ p ∈ children n t, p ∈ frame n ∧ leftHalf p ∧ p.2 = level + 1 := by
  intro p hp
  obtain ⟨inside, left, q, hq, k, hk, shape⟩ := mem_children.mp hp
  exact ⟨inside, left, (congrArg Prod.snd shape).trans (congrArg (· + 1) (h q hq))⟩

theorem computeLayers_correct (n fuel level : ℕ) (available : Finset Cell) (rem : ℕ)
    (enough : rem ≤ fuel)
    (valid : ∀ p ∈ available, p ∈ frame n ∧ leftHalf p ∧ p.2 = level) :
    computeLayers n fuel level available rem = (completions n level available rem).card := by
  induction fuel generalizing level available rem with
  | zero =>
    have empty : rem = 0 := by omega
    subst rem
    rw [completions_zero]
    rfl
  | succ fuel ih =>
    cases rem with
    | zero =>
      rw [completions_zero]
      rfl
    | succ rem =>
      rw [computeLayers, completions_succ _ _ _ _ valid]
      apply sum_congr rfl
      intro t ht
      obtain ⟨subset, positive, _⟩ := mem_filter.mp ht
      exact ih (level + 1) (children n t) (rem + 1 - t.card) (by omega)
        (available_children fun p hp => (valid p (mem_powerset.mp subset hp)).2.2)

def countLayers (n : ℕ) : ℕ := computeLayers n (n + 1) 0 {(0, 0)} (n + 1)

theorem countLayers_eq (n : ℕ) : countLayers n = fourCount leftHalf n := by
  rw [fourCount_eq_completions, countLayers, computeLayers_correct n (n + 1) 0 _ (n + 1) le_rfl]
  intro p hp
  rw [mem_singleton] at hp
  subst p
  simp [frame, leftHalf]


end HalfPlaneLayers
