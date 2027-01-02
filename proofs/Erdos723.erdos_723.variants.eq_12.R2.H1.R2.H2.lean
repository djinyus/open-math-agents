import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/723
-- The difference of the two sums is the unique element outside the image.

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2.H2 := by
  unfold OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2.H2
  classical
  intro G _ _ n h f hf x
  let S := univ.image f
  have size : S.card = n := by simp [S, card_image_of_injective _ hf]
  have one : (univ \ S).card = 1 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, h, size]; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp one
  have sums : (∑ y : G, y) = z + ∑ j, f j := by
    rw [← sum_sdiff (subset_univ S), hz, sum_singleton]
    simp only [S, sum_image hf.injOn]
  rw [sums, add_sub_cancel_right]
  have out : z ∉ S := (mem_sdiff.mp (show z ∈ univ \ S by rw [hz]; exact mem_singleton_self _)).2
  exact fun eq => out (mem_image.mpr ⟨x, mem_univ _, eq⟩)
