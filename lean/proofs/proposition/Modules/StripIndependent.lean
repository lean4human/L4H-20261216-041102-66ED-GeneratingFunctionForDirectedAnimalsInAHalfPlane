import Mathlib

namespace HalfPlaneStrip

open Finset

def Independent (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, b ≠ a + 1 ∧ b ≠ a + 3

instance independentDecidable (S : Finset ℕ) : Decidable (Independent S) := by
  unfold Independent
  infer_instance

def independentSets (width : ℕ) : Finset (Finset ℕ) :=
  (range width).powerset.filter Independent

theorem mem_sets {S : Finset ℕ} {width : ℕ} :
    S ∈ independentSets width ↔ S ⊆ range width ∧ Independent S := by
  simp [independentSets]

def shift (k : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (· + k)

def unshift (k : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (· - k)

theorem mem_shift {k x : ℕ} {S : Finset ℕ} :
    x ∈ shift k S ↔ ∃ y ∈ S, x = y + k := by
  simp [shift, eq_comm]

theorem mem_unshift {k x : ℕ} {S : Finset ℕ} :
    x ∈ unshift k S ↔ ∃ y ∈ S, x = y - k := by
  simp [unshift, eq_comm]

theorem unshift_shift (k : ℕ) (S : Finset ℕ) : unshift k (shift k S) = S := by
  ext x
  constructor
  · rintro h
    obtain ⟨y, hy, h⟩ := mem_unshift.mp h
    obtain ⟨z, hz, shape⟩ := mem_shift.mp hy
    have same : x = z := by omega
    exact same ▸ hz
  · exact fun h => mem_unshift.mpr ⟨x + k, mem_shift.mpr ⟨x,h,rfl⟩, by omega⟩

theorem shift_unshift (k : ℕ) (S : Finset ℕ) (bounds : ∀ x ∈ S, k ≤ x) :
    shift k (unshift k S) = S := by
  ext x
  constructor
  · rintro h
    obtain ⟨y,hy, h⟩ := mem_shift.mp h
    obtain ⟨z,hz,shape⟩ := mem_unshift.mp hy
    have hz' := bounds z hz
    have same : x = z := by omega
    exact same ▸ hz
  · intro hx
    have hx' := bounds x hx
    exact mem_shift.mpr ⟨x-k, mem_unshift.mpr ⟨x,hx,rfl⟩, by omega⟩

@[simp] theorem card_shift (k : ℕ) (S : Finset ℕ) : (shift k S).card = S.card := by
  apply card_image_of_injective
  intro a b same
  dsimp at same
  omega

theorem shift_sets {width k : ℕ} {S : Finset ℕ} (h : S ∈ independentSets width) :
    shift k S ∈ independentSets (width + k) := by
  obtain ⟨bound, ind⟩ := mem_sets.mp h
  refine mem_sets.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_shift.mp hx
    have := mem_range.mp (bound ha)
    exact mem_range.mpr (by omega)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_shift.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_shift.mp hy
    obtain ⟨one, three⟩ := ind a ha b hb
    exact ⟨by omega, by omega⟩

theorem unshift_sets {width k : ℕ} {S : Finset ℕ} (h : S ∈ independentSets (width+k))
    (bounds : ∀ x ∈ S, k ≤ x) : unshift k S ∈ independentSets width := by
  obtain ⟨bound, ind⟩ := mem_sets.mp h
  refine mem_sets.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_unshift.mp hx
    have low := bounds a ha
    have high := mem_range.mp (bound ha)
    exact mem_range.mpr (by omega)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_unshift.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_unshift.mp hy
    obtain ⟨one, three⟩ := ind a ha b hb
    have ka := bounds a ha
    have kb := bounds b hb
    exact ⟨by omega, by omega⟩

def Z {K : Type} [CommRing K] (t : K) (width : ℕ) : K :=
  ∑ S ∈ independentSets width, t ^ S.card

theorem omit_zero {K : Type} [CommRing K] (t : K) (width : ℕ) :
    (∑ S ∈ (independentSets (width+1)).filter (0 ∉ ·), t ^ S.card) = Z t width := by
  unfold Z
  refine sum_nbij' (unshift 1) (shift 1) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨valid, origin⟩ := mem_filter.mp h
    refine unshift_sets valid fun x hx => ?_
    by_contra small
    exact origin (show x = 0 by omega ▸ hx)
  · intro S h
    refine mem_filter.mpr ⟨shift_sets h, ?_⟩
    rintro zero
    obtain ⟨q,hq,bad⟩ := mem_shift.mp zero
    omega
  · intro S h
    refine shift_unshift 1 S fun x hx => ?_
    have origin := (mem_filter.mp h).2
    by_contra small
    have hx0 : x = 0 := by omega
    exact origin (hx0 ▸ hx)
  · intro S h
    exact unshift_shift 1 S
  · intro S h
    congr 1
    have inv : shift 1 (unshift 1 S) = S := by
      refine shift_unshift 1 S fun x hx => ?_
      have origin := (mem_filter.mp h).2
      by_contra small
      have hx0 : x = 0 := by omega
      exact origin (hx0 ▸ hx)
    exact (congrArg card inv).symm.trans (card_shift 1 _)

end HalfPlaneStrip
