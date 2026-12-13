import OMAReductions.R_OeisA34693_exists_k_stronger_R2

/-!
Shorter proof by @djinyus based on @MBimrose's proof in PR #166921.
Use k ≤ 1 + (k - 1) in ℕ, which also handles k = 0.
-/

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  intro h n hn
  obtain ⟨k,hk,hp⟩ := h n hn
  refine ⟨k, ?_, hp⟩
  have le : (k : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 1 + (k - 1) by omega)
  apply le.trans_lt
  apply add_lt_add_right
  have hr : 0 ≤ Real.nthRoot 4 (n : ℝ) := by
    rw [Real.nthRoot_of_nonneg (by positivity)]
    positivity
  apply (pow_lt_pow_iff_left₀ (by positivity) (pow_nonneg hr 3) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm 3 4, pow_mul,
    Real.pow_nthRoot _ (Or.inl ⟨by decide, by positivity⟩)]
  exact_mod_cast hk
