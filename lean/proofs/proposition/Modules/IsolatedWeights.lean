import StripWeights

namespace HalfPlaneStrip

open Finset

def Separated (A B : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, b ≠ a + 1 ∧ b ≠ a + 3 ∧ a ≠ b + 1 ∧ a ≠ b + 3

theorem Independent.mono {A B : Finset ℕ} (h : Independent A) (sub : B ⊆ A) :
    Independent B := fun a ha b hb => h a (sub ha) b (sub hb)

theorem independent_union {A B : Finset ℕ} (ha : Independent A) (hb : Independent B)
    (sep : Separated A B) : Independent (A ∪ B) := by
  intro a ma b mb
  rcases mem_union.mp ma with ma | ma <;> rcases mem_union.mp mb with mb | mb
  · exact ha a ma b mb
  · let h := sep a ma b mb
    exact ⟨h.1, h.2.1⟩
  · let h := sep b mb a ma
    exact ⟨h.2.2.1, h.2.2.2⟩
  · exact hb a ma b mb

theorem separated_mono {A B C D : Finset ℕ} (h : Separated A B)
    (left : C ⊆ A) (right : D ⊆ B) : Separated C D :=
  fun a ha b hb => h a (left ha) b (right hb)

theorem sum_subset_weights {K : Type} [CommRing K] (t : K) (S : Finset ℕ) :
    (∑ A ∈ S.powerset, t ^ A.card) = (1 + t) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    rw [sum_powerset_insert absent, card_insert_of_notMem absent, ih,
      pow_succ', add_mul, one_mul, ← ih, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro T hT
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hT) absent), pow_succ']

theorem partition_union_isolated {K : Type} [CommRing K] (t : K) (S R : Finset ℕ)
    (sep : Separated S R) (ind : Independent S) (dis : Disjoint S R) :
    partition t (S ∪ R) = (1+t)^S.card * partition t R := by
  classical
  unfold partition
  rw [← sum_subset_weights, sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← sum_product']
  refine sum_nbij'
    (fun I : Finset ℕ => (I ∩ S, I ∩ R))
    (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨_, hi⟩ := mem_restricted.mp hI
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_restricted.mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩⟩
  · rintro ⟨A,B⟩ hp
    obtain ⟨left,right⟩ := mem_product.mp hp
    have suba := mem_powerset.mp left
    have subb := mem_restricted.mp right
    refine mem_restricted.mpr ⟨union_subset_union suba subb.1,
      independent_union (ind.mono suba) subb.2 (separated_mono sep suba subb.1)⟩
  · intro I hI
    have sub := (mem_restricted.mp hI).1
    ext x
    constructor
    · intro hx
      exact (mem_union.mp hx).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
    · intro hx
      rcases mem_union.mp (sub hx) with left | right
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,left⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,right⟩)
  · rintro ⟨A,B⟩ hp
    obtain ⟨left,right⟩ := mem_product.mp hp
    have ha := mem_powerset.mp left
    have hb := (mem_restricted.mp right).1
    have dj := disjoint_left.mp dis
    apply Prod.ext
    · ext x
      constructor
      · intro hx
        obtain ⟨hu, hs⟩ := mem_inter.mp hx
        exact (mem_union.mp hu).elim id (fun q => False.elim (dj hs (hb q)))
      · intro hx
        exact mem_inter.mpr ⟨mem_union_left _ hx,ha hx⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hu, hr⟩ := mem_inter.mp hx
        exact (mem_union.mp hu).elim (fun q => False.elim (dj (ha q) hr)) id
      · intro hx
        exact mem_inter.mpr ⟨mem_union_right _ hx,hb hx⟩
  · intro I hI
    have sub := (mem_restricted.mp hI).1
    have cover : (I ∩ S) ∪ (I ∩ R) = I := by
      ext x
      rw [mem_union]
      simp only [mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        (mem_union.mp (sub h)).elim (fun q => Or.inl ⟨h,q⟩) (fun q => Or.inr ⟨h,q⟩)⟩
    have disjointParts : Disjoint (I ∩ S) (I ∩ R) :=
      dis.mono inter_subset_right inter_subset_right
    change t ^ I.card = t ^ (I ∩ S).card * t ^ (I ∩ R).card
    rw [← pow_add, ← card_union_of_disjoint disjointParts, cover]


end HalfPlaneStrip
