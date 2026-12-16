import StripWidth

namespace HalfPlaneStrip

open Finset

def restricted (domain : Finset ℕ) : Finset (Finset ℕ) :=
  domain.powerset.filter Independent

theorem mem_restricted {S domain : Finset ℕ} :
    S ∈ restricted domain ↔ S ⊆ domain ∧ Independent S := by
  simp [restricted]

def partition {K : Type} [CommRing K] (t : K) (domain : Finset ℕ) : K :=
  ∑ I ∈ restricted domain, t ^ I.card

def weightContaining {K : Type} [CommRing K] (t : K) (domain S : Finset ℕ) : K :=
  ∑ I ∈ restricted domain with S ⊆ I, t ^ I.card

theorem inclusion_exclusion {K : Type} [CommRing K] (t : K) (domain U : Finset ℕ) :
    (∑ T ∈ U.powerset, (-1 : K) ^ T.card * weightContaining t domain T) =
      partition t (domain \ U) := by
  classical
  unfold weightContaining partition
  simp_rw [sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ I ∈ restricted domain,
        (∑ T ∈ (U ∩ I).powerset, (-1 : K)^T.card) * t ^ I.card := by
      apply sum_congr rfl
      intro I hI
      rw [sum_mul]
      have scope : U.powerset.filter (· ⊆ I) = (U ∩ I).powerset := by
        ext T
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨left,right⟩ x hx
          exact mem_inter.mpr ⟨left hx,right hx⟩
        · exact fun h => ⟨fun x hx => (mem_inter.mp (h hx)).1,
            fun x hx => (mem_inter.mp (h hx)).2⟩
      rw [← scope, sum_filter]
    _ = ∑ I ∈ restricted domain,
        if U ∩ I = ∅ then t ^ I.card else 0 := by
      apply sum_congr rfl
      intro I hI
      have cancel := congrArg (Int.castRingHom K)
        (sum_powerset_neg_one_pow_card (x := U ∩ I))
      by_cases empty : U ∩ I = ∅
      · simp [empty]
      · simpa [map_sum, map_pow, empty] using
          congrArg (fun a : K => a * t ^ I.card) cancel
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext I
      simp only [mem_filter, mem_restricted]
      constructor
      · rintro ⟨⟨inside, indep⟩, empty⟩
        refine ⟨?_,indep⟩
        intro x hx
        refine mem_sdiff.mpr ⟨inside hx, ?_⟩
        intro hu
        have clash : x ∈ U ∩ I := mem_inter.mpr ⟨hu,hx⟩
        simp only [empty, notMem_empty] at clash
      · rintro ⟨inside, indep⟩
        refine ⟨⟨inside.trans sdiff_subset, indep⟩, ?_⟩
        ext x
        simp only [mem_inter, notMem_empty, iff_false, not_and]
        exact fun hu hx => (mem_sdiff.mp (inside hx)).2 hu


end HalfPlaneStrip
