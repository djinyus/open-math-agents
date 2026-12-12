import OMAReductions.R_oeis_a250844_R1

/-!
# A250844, separating the ordering question from the prime pair question

Source: https://oeis.org/A250844
Credit: @djinyus

An intervening term between 7+y^7 and 49+y^7 would have the form y^7+c
with 7<c<49. Since the seventh-power bases are even, reducing modulo 128
leaves c in {17,23,33,39}. Modulo 49 only 17 survives. That shift requires
an even exponent of 7, and is impossible modulo 43.

The theorem isolation below proves H1 without a primality assumption.
Thus the only outstanding input is H2, the simultaneous primality of
two degree-seven polynomials at arbitrarily large arguments. No general
lower bound on gaps, or infinitude of the sequence, is assumed.
-/

namespace OMA.R_oeis_a250844_R1_H2_R1

open OMA.S_oeis_a250844

/-- No intermediate value, even before imposing primality. -/
def H1 : Prop := ∀ y z u : ℕ, 2 ∣ y → 2 ∣ z → 0 < u →
  7+y^7 < 7^u+z^7 → 49+y^7 ≤ 7^u+z^7

/-- Simultaneous prime values with no reference to the ordering of terms. -/
def H2 : Prop := ∀ B : ℕ, ∃ y > B, (7+y^7).Prime ∧ (49+y^7).Prime

lemma period (m k u : ℕ) (hk : 7^k ≡ 1 [MOD m]) :
    7^u % m = 7^(u%k) % m := by
  have h := (hk.pow (u/k)).mul_left (7^(u%k))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
  exact h

lemma even7 {x : ℕ} (h : 2 ∣ x) : x^7 % 128 = 0 := by
  obtain ⟨v,rfl⟩ := h
  rw [mul_pow]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right (2^7) _)

lemma shifts {y z u c : ℕ} (hy : 2 ∣ y) (hz : 2 ∣ z)
    (lo : 7 < c) (hi : c < 49) (h : 7^u+z^7 = y^7+c) :
    (c = 17 ∧ 2 ∣ u) ∨ c = 23 ∨ c = 33 ∨ c = 39 := by
  have ey : y^7 % 128 = 0 := even7 hy
  have ez : z^7 % 128 = 0 := even7 hz
  have hc : 7^(u%16) % 128 = c := by
    rw [← period 128 16 u (by decide)]
    omega
  have tab : ∀ i : Fin 16, let r := 7^i.val % 128
      7 < r → r < 49 → (r = 17 ∧ i.val = 6) ∨ r = 23 ∨ r = 33 ∨ r = 39 := by
    decide +kernel
  have ht := tab ⟨u%16,Nat.mod_lt _ (by decide)⟩
  dsimp only at ht
  rw [hc] at ht
  specialize ht lo hi
  omega

lemma mod49 (y : ℕ) : y^7 % 49 = (y%7)^7 % 49 := by
  have ht : ∀ i : Fin 49, i.val^7 % 49 = (i.val%7)^7 % 49 := by decide +kernel
  have h := ht ⟨y%49,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [Nat.mod_mod_of_dvd y (by decide : 7 ∣ 49)] at h
  rw [Nat.pow_mod y 7 49]
  exact h

lemma only17 {y z u c : ℕ} (hu : 2 ≤ u) (h : 7^u+z^7 = y^7+c)
    (hs : c = 23 ∨ c = 33 ∨ c = 39) : False := by
  have tab : ∀ i j : Fin 7, ∀ d ∈ [23,33,39],
      j.val^7 % 49 ≠ (i.val^7 % 49 + d) % 49 := by decide +kernel
  have ne := tab ⟨y%7,Nat.mod_lt _ (by decide)⟩ ⟨z%7,Nat.mod_lt _ (by decide)⟩
    c (by simpa using hs)
  dsimp only at ne
  rw [← mod49, ← mod49] at ne
  have he : 7^u % 49 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 7 hu)
  omega

lemma mod43 (y : ℕ) : y^7 % 43 ∈ [0,1,6,7,36,37,42] := by
  have ht : ∀ i : Fin 43, i.val^7 % 43 ∈ [0,1,6,7,36,37,42] := by decide +kernel
  rw [Nat.pow_mod y 7 43]
  exact ht ⟨y%43,Nat.mod_lt _ (by decide)⟩

lemma no17 {y z u : ℕ} (hu : 2 ∣ u) (h : 7^u+z^7 = y^7+17) : False := by
  have ht : 7^u % 43 ∈ [1,6,36] := by
    rw [period 43 6 u (by decide)]
    have cases : u%6 = 0 ∨ u%6 = 2 ∨ u%6 = 4 := by omega
    rcases cases with h0|h0|h0 <;> rw [h0] <;> decide
  have tab : ∀ i ∈ [1,6,36], ∀ j ∈ [0,1,6,7,36,37,42],
      ∀ k ∈ [0,1,6,7,36,37,42], (i+j)%43 ≠ (k+17)%43 := by decide +kernel
  have he := tab _ ht _ (mod43 z) _ (mod43 y)
  omega

theorem isolation : H1 := by
  intro y z u hy hz hu lo
  by_contra! hi
  let c := 7^u+z^7-y^7
  have eq : 7^u+z^7 = y^7+c := by omega
  have h := shifts hy hz (show 7 < c by omega) (by omega) eq
  rcases h with ⟨hc,he⟩ | rest
  · rw [hc] at eq
    exact no17 he eq
  · have h2 : 2 ≤ u := by
      by_contra! h1
      rw [show u = 1 by omega, pow_one] at eq
      have ey : y^7 % 128 = 0 := even7 hy
      have ez : z^7 % 128 = 0 := even7 hz
      omega
    exact only17 h2 eq rest

lemma base_even {u z : ℕ} (hu : 0 < u) (hp : (7^u+z^7).Prime) : 2 ∣ z := by
  by_contra h
  have oz : Odd z := Nat.not_even_iff_odd.mp (fun he => h he.two_dvd)
  have eo : Even (7^u+z^7) := (show Odd (7:ℕ) by decide).pow.add_odd oz.pow
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp eo.two_dvd
  have hl := Nat.pow_le_pow_right (show 0 < 7 by decide) hu
  rw [pow_one] at hl
  omega

lemma consecutive (avoid : H1) {y : ℕ} (hy : 0 < y)
    (hp : (7+y^7).Prime) (hq : (49+y^7).Prime) :
    ∃ n : ℕ, a n = 7+y^7 ∧ a (n+1) = 49+y^7 := by
  classical
  have he := base_even (u := 1) (z := y) (by decide) hp
  have term : IsTerm (7+y^7) := ⟨hp,1,y,by decide,hy,rfl⟩
  have term' : IsTerm (49+y^7) := ⟨hq,2,y,by decide,hy,rfl⟩
  obtain ⟨n,hn,hp'⟩ := Nat.exists_lt_card_nth_eq term
  refine ⟨n,hp',?_⟩
  unfold a
  rw [← Nat.count_nth_succ hn,hp',Nat.nth_count_eq_sInf]
  let S := {w : ℕ | IsTerm w ∧ 7+y^7+1 ≤ w}
  have top : 49+y^7 ∈ S := ⟨term',by omega⟩
  refine le_antisymm (Nat.sInf_le top) ?_
  have lower : ∀ w ∈ S, 49+y^7 ≤ w := by
    rintro w ⟨⟨hw,u,z,hu,_,rfl⟩,hle⟩
    exact avoid y z u he (base_even hu hw) hu (by omega)
  exact lower _ (Nat.sInf_mem ⟨_,top⟩)

theorem main : H1 → H2 → OMA.R_oeis_a250844_R1.H2 := by
  intro avoid pairs
  change Set.Infinite {n : ℕ | a (n+1) = a n + 42}
  intro hf
  obtain ⟨B,hB⟩ := (hf.image a).bddAbove
  obtain ⟨y,hy,hp,hq⟩ := pairs B
  obtain ⟨n,hp',hq'⟩ := consecutive avoid (Nat.zero_lt_of_lt hy) hp hq
  have hn : n ∈ {n : ℕ | a (n+1) = a n + 42} := by
    change a (n+1) = a n + 42
    omega
  have upper : a n ≤ B := hB ⟨n,hn,rfl⟩
  have := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hy) (show 1 ≤ 7 by decide)
  rw [pow_one] at this
  omega

end OMA.R_oeis_a250844_R1_H2_R1
