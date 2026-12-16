import Mathlib

def fourAnimal (S : Finset (ℕ × ℕ)) : Prop :=
  (0, 0) ∈ S ∧ ∀ p ∈ S, p = (0, 0) ∨
    ∃ q ∈ S, ∃ k : ℕ, k ≤ 3 ∧ p = (q.1 + k, q.2 + 1)

def leftHalf (p : ℕ × ℕ) : Prop := 2 * p.1 ≤ 3 * p.2

noncomputable def fourCount (side : (ℕ × ℕ) → Prop) (n : ℕ) : ℕ := by
  classical
  exact (((Finset.range (3 * n + 1) ×ˢ Finset.range (n + 1)).powerset).filter
    (fun S => S.card = n + 1 ∧ fourAnimal S ∧ ∀ p ∈ S, side p)).card

noncomputable def fourSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (fourCount leftHalf n : ℤ))

def wishpool_target_prop : Prop :=
  let A := fourSeries
  let x : PowerSeries ℤ := PowerSeries.X
  let P := 1 + x * A
  A = 1 + 2 * x * A + 4 * x^2 * A^2 + 3 * x^3 * A^3 + x^4 * A^4 ∧
  P^2 = 1 + x + x * P^5
