import IsolatedWeights

namespace HalfPlaneStrip

open Finset

def neighbors (domain S : Finset ℕ) : Finset ℕ :=
  domain.filter (fun b => ∃ a ∈ S, b = a + 1 ∨ b = a + 3 ∨ a = b + 1 ∨ a = b + 3)

theorem mem_neighbors {domain S : Finset ℕ} {b : ℕ} :
    b ∈ neighbors domain S ↔ b ∈ domain ∧
      ∃ a ∈ S, b = a + 1 ∨ b = a + 3 ∨ a = b + 1 ∨ a = b + 3 :=
  mem_filter

theorem avoid_neighbors {domain S : Finset ℕ} (ind : Independent S) :
    Disjoint S (neighbors domain S) := by
  apply disjoint_left.mpr
  intro b hb hn
  obtain ⟨_, a, ha, near⟩ := mem_neighbors.mp hn
  obtain ⟨h1,h3⟩ := ind a ha b hb
  obtain ⟨h1',h3'⟩ := ind b hb a ha
  tauto

theorem separated_after_deleting (domain S : Finset ℕ) :
    Separated S (domain \ (S ∪ neighbors domain S)) := by
  intro a ha b hb
  obtain ⟨inside, absent⟩ := mem_sdiff.mp hb
  have hn : b ∉ neighbors domain S := fun h => absent (mem_union_right _ h)
  have nowhere : ¬ (b = a + 1 ∨ b = a + 3 ∨ a = b + 1 ∨ a = b + 3) := fun near =>
    hn (mem_neighbors.mpr ⟨inside, a, ha, near⟩)
  tauto

theorem residual_disjoint (domain S : Finset ℕ) :
    Disjoint S (domain \ (S ∪ neighbors domain S)) := by
  exact disjoint_left.mpr fun x hx hres => (mem_sdiff.mp hres).2 (mem_union_left _ hx)

theorem partition_delete_neighbors {K : Type} [CommRing K] (t : K) (domain S : Finset ℕ)
    (inside : S ⊆ domain) (ind : Independent S) :
    partition t (domain \ neighbors domain S) =
      (1+t)^S.card * partition t (domain \ (S ∪ neighbors domain S)) := by
  have hd := disjoint_left.mp (avoid_neighbors (domain := domain) ind)
  have split : domain \ neighbors domain S = S ∪ (domain \ (S ∪ neighbors domain S)) := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨ho, hn⟩
      by_cases hs : x ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨ho, by tauto⟩
    · rintro (h | ⟨h, missing⟩)
      · exact ⟨inside h, hd h⟩
      · exact ⟨h, fun hn => missing (Or.inr hn)⟩
  rw [split]
  exact partition_union_isolated t _ _ (separated_after_deleting domain S) ind
    (residual_disjoint domain S)

theorem containing_delete_neighbors {K : Type} [CommRing K] (t : K) (domain S : Finset ℕ)
    (inside : S ⊆ domain) (ind : Independent S) :
    weightContaining t domain S =
      t ^ S.card * partition t (domain \ (S ∪ neighbors domain S)) := by
  classical
  unfold weightContaining partition
  rw [Finset.mul_sum]
  refine sum_nbij' (fun I => I \ S) (fun R => S ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hi, hs⟩ := mem_filter.mp hI
    obtain ⟨sub, valid⟩ := mem_restricted.mp hi
    refine mem_restricted.mpr ⟨?_, valid.mono sdiff_subset⟩
    intro x hx
    obtain ⟨hIx, hSx⟩ := mem_sdiff.mp hx
    apply mem_sdiff.mpr
    refine ⟨sub hIx, ?_⟩
    intro bad
    rcases mem_union.mp bad with inS | inNeighbors
    · exact hSx inS
    · obtain ⟨_, a, ha, near⟩ := mem_neighbors.mp inNeighbors
      obtain ⟨h1,h3⟩ := valid a (hs ha) x hIx
      obtain ⟨h1',h3'⟩ := valid x hIx a (hs ha)
      tauto
  · intro R hR
    have facts := mem_restricted.mp hR
    exact mem_filter.mpr ⟨mem_restricted.mpr ⟨union_subset inside (facts.1.trans sdiff_subset),
      independent_union ind facts.2 (separated_mono (separated_after_deleting domain S)
        Subset.rfl facts.1)⟩, subset_union_left⟩
  · intro I hI
    exact union_sdiff_of_subset (mem_filter.mp hI).2
  · intro R hR
    have sub := (mem_restricted.mp hR).1
    have dis : Disjoint S R := (residual_disjoint domain S).mono_right sub
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hx => hx.1.resolve_left hx.2, fun hx =>
      ⟨Or.inr hx, fun hs => disjoint_left.mp dis hs hx⟩⟩
  · intro I hI
    have covers := (mem_filter.mp hI).2
    have card : S.card + (I \ S).card = I.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset covers]
    rw [← pow_add, card]

theorem strip_weight_identity {K : Type} [CommRing K] (t : K) (domain S : Finset ℕ)
    (inside : S ⊆ domain) (ind : Independent S) :
    (1+t)^S.card * weightContaining t domain S =
      t ^ S.card * ∑ T ∈ (neighbors domain S).powerset, (-1 : K) ^ T.card *
        weightContaining t domain T := by
  rw [inclusion_exclusion, partition_delete_neighbors t domain S inside ind,
    containing_delete_neighbors t domain S inside ind]
  ring


end HalfPlaneStrip
