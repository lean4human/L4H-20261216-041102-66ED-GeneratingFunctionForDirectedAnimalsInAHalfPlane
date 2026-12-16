import ExecutableLayers
import StripPolynomial

namespace HalfPlaneStrip

open Finset HalfPlaneLayers

def coordinate (level : ℕ) (p : Cell) : ℕ := 3 * level - 2 * p.1

def wave (level : ℕ) (S : Finset Cell) : Finset ℕ := S.image (coordinate level)

def RowValid (level : ℕ) (S : Finset Cell) : Prop :=
  ∀ p ∈ S, p.2 = level ∧ leftHalf p

theorem coordinate_injOn {level : ℕ} {S : Finset Cell}
    (valid : RowValid level S) : Set.InjOn (coordinate level) (↑S : Set Cell) := by
  intro a ma b mb eq
  have va := valid a ma
  have vb := valid b mb
  unfold leftHalf at va vb
  unfold coordinate at eq
  apply Prod.ext <;> omega

theorem wave_card {S : Finset Cell} {level : ℕ} (valid : RowValid level S) :
    (wave level S).card = S.card :=
  card_image_of_injOn (coordinate_injOn valid)

theorem wave_bound {S : Finset Cell} {level : ℕ} : ∀ x ∈ wave level S, x ≤ 3*level := by
  intro x h
  obtain ⟨p, hp, rfl⟩ := mem_image.mp h
  exact Nat.sub_le _ _

theorem children_rowValid {n level : ℕ} {S : Finset Cell} (valid : RowValid level S) :
    RowValid (level+1) (children n S) := by
  intro p hp
  obtain ⟨_, side, q, hq, k, hk, rfl⟩ := mem_children.mp hp
  exact ⟨congrArg (· + 1) (valid q hq).1, side⟩

theorem neighbors_wave {n level width : ℕ} {S : Finset Cell}
    (valid : RowValid level S) (height : level+1 ≤ n) (wide : 3*(level+1) < width) :
    neighbors (range width) (wave level S) = wave (level+1) (children n S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, a, ha, diff⟩ := mem_neighbors.mp hx
    obtain ⟨q, hq, hax⟩ := mem_image.mp ha
    have v := valid q hq
    have hside := v.2
    unfold leftHalf at hside
    unfold coordinate at hax
    have steps : ∃ k : ℕ, k ≤ 3 ∧ x + 2*(q.1+k) = 3*(level+1) := by
      rcases diff with h | h | h | h
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
      · exact ⟨3, by omega, by omega⟩
    obtain ⟨k,hk,eq⟩ := steps
    have side : leftHalf (q.1+k,q.2+1) := by
      unfold leftHalf
      dsimp
      omega
    have inside : (q.1+k,q.2+1) ∈ frame n := by
      apply mem_product.mpr
      exact ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    exact mem_image.mpr ⟨_, mem_children.mpr ⟨inside,side,q,hq,k,hk,rfl⟩, by
      unfold coordinate
      dsimp
      omega⟩
  · intro hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp hx
    obtain ⟨_,side,q,hq,k,hk,rfl⟩ := mem_children.mp hp
    have v := valid q hq
    have hside := v.2
    unfold leftHalf at side hside
    unfold coordinate at eq
    refine mem_neighbors.mpr ⟨mem_range.mpr (by omega), coordinate level q,
      mem_image.mpr ⟨q,hq,rfl⟩, ?_⟩
    unfold coordinate
    interval_cases k
    · right; left; omega
    · left; omega
    · right; right; left; omega
    · right; right; right; omega

theorem image_filter_preimage {S : Finset Cell} {level : ℕ}
    (D : Finset ℕ) (sub : D ⊆ wave level S) :
    wave level (S.filter fun p => coordinate level p ∈ D) = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  · intro hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,eq.symm ▸ hx⟩,eq⟩

theorem filter_preimage_image {S T : Finset Cell} {level : ℕ}
    (valid : RowValid level S) (sub : T ⊆ S) :
    (S.filter fun p => coordinate level p ∈ wave level T) = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨inside, code⟩ := mem_filter.mp hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp code
    have same := coordinate_injOn valid (sub hp) inside eq
    exact same ▸ hp
  · intro hx
    exact mem_filter.mpr ⟨sub hx,mem_image.mpr ⟨x,hx,rfl⟩⟩


end HalfPlaneStrip
