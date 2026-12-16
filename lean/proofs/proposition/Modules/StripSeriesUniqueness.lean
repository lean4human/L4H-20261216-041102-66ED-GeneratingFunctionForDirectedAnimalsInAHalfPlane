import SignedStripRecurrence

namespace HalfPlaneStrip

open Finset PowerSeries

def SameParity (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2

theorem SameParity.mono {S T : Finset ℕ} (h : SameParity S) (sub : T ⊆ S) :
    SameParity T := fun a ha b hb => h a (sub ha) b (sub hb)

theorem SameParity.independent {S : Finset ℕ} (h : SameParity S) : Independent S := by
  intro a ha b hb
  have parity := h a ha b hb
  omega

theorem same_parity_neighbors {S domain : Finset ℕ} (h : SameParity S) :
    SameParity (neighbors domain S) := by
  intro a ha b hb
  obtain ⟨_, x, hx, nearA⟩ := mem_neighbors.mp ha
  obtain ⟨_, y, hy, nearB⟩ := mem_neighbors.mp hb
  have hp := h x hx y hy
  omega

theorem parity_recurrence_unique {K : Type} [CommRing K]
    (domain : Finset ℕ) (A B : Finset ℕ → PowerSeries K)
    (A_empty : A ∅ = B ∅)
    (recA : ∀ S, S ⊆ domain → SameParity S → S.Nonempty →
      A S = X ^ S.card * ∑ D ∈ (neighbors domain S).powerset, A D)
    (recB : ∀ S, S ⊆ domain → SameParity S → S.Nonempty →
      B S = X ^ S.card * ∑ D ∈ (neighbors domain S).powerset, B D) :
    ∀ S, S ⊆ domain → SameParity S → A S = B S := by
  have coeffEq (n : ℕ) : ∀ S, S ⊆ domain → SameParity S →
      coeff n (A S) = coeff n (B S) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S sub parity
      by_cases empty : S = ∅
      · rw [empty, A_empty]
      · have nonempty := nonempty_iff_ne_empty.mpr empty
        rw [recA S sub parity nonempty, recB S sub parity nonempty,
          coeff_X_pow_mul', coeff_X_pow_mul']
        split
        · simp only [map_sum]
          apply sum_congr rfl
          intro D mem
          have contained := mem_powerset.mp mem
          have positive := card_pos.mpr nonempty
          have domainSub : neighbors domain S ⊆ domain := filter_subset _ _
          exact ih _ (by omega) D (contained.trans domainSub) ((same_parity_neighbors parity).mono contained)
        · rfl
  intro S sub parity
  ext n
  exact coeffEq n S sub parity


end HalfPlaneStrip
