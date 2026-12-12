import OMAReductions.R_oeis_a250844_R1

/-!
# A250844, classification of gaps of 42

Source: https://oeis.org/A250844 (Robert Israel's conjecture)
Credit: @djinyus

The smaller term must use exponent one. Indeed, the gap vanishes modulo
7, so the two seventh-power bases agree modulo 7. Their seventh powers
then agree modulo 49, where the only possible first summands are 7 and 0.
Once the smaller term is known, adding 42 gives the desired representation
of the larger term, without any uniqueness assumption or infinitude claim.
-/

open OMA.S_oeis_a250844

namespace Gap42

lemma seventh (y : ℕ) : y^7 % 7 = y % 7 ∧ y^7 % 49 = (y%7)^7 % 49 := by
  have check : ∀ i : Fin 49, i.val^7 % 7 = i.val % 7 ∧
      i.val^7 % 49 = (i.val%7)^7 % 49 := by decide +kernel
  have h := check ⟨y%49,Nat.mod_lt _ (by decide)⟩
  change (y%49)^7 % 7 = y%49%7 ∧ (y%49)^7 % 49 = (y%49%7)^7 % 49 at h
  rw [Nat.pow_mod (y%49) 7 7,Nat.mod_mod_of_dvd y (by decide : 7 ∣ 49)] at h
  rw [Nat.pow_mod y 7 7,Nat.pow_mod y 7 49]
  exact h

lemma first {x u y z : ℕ} (hx : 0 < x) (hu : 0 < u)
    (h : 7^u + z^7 = 7^x + y^7 + 42) : x = 1 := by
  have dx : 7^x % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow (dvd_refl 7) hx.ne')
  have du : 7^u % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow (dvd_refl 7) hu.ne')
  obtain ⟨hy,hy'⟩ := seventh y
  obtain ⟨hz,hz'⟩ := seventh z
  have he : z % 7 = y % 7 := by omega
  rw [he] at hz'
  have hu' : 7^u % 49 = 7 ∨ 7^u % 49 = 0 := by
    by_cases h1 : u = 1
    · left; rw [h1]; decide
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 7 (show 2 ≤ u by omega)))
  by_contra hn
  have hx' : 7^x % 49 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 7 (show 2 ≤ x by omega))
  omega

end Gap42

theorem OMA.solution : OMA.R_oeis_a250844_R1.H3 := by
  intro n gap
  have bound (hf : (Set.ofPred IsTerm).Finite) : n+1 < hf.toFinset.card := by
    by_contra! h
    have hz : a (n+1) = 0 := Nat.nth_of_card_le hf h
    omega
  obtain ⟨_,x,y,hx,_,hp⟩ := Nat.nth_mem (p := IsTerm) n (fun hf => lt_trans (Nat.lt_succ_self n) (bound hf))
  obtain ⟨_,u,z,hu,_,hq⟩ := Nat.nth_mem (p := IsTerm) (n+1) bound
  change a n = _ at hp
  change a (n+1) = _ at hq
  have one := Gap42.first hx hu (y := y) (z := z) (by rw [← hq,← hp,gap])
  rw [one] at hp
  exact ⟨y,hp,by omega⟩
