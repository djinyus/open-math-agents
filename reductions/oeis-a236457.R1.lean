import OMAStatements.S_oeis_a236457

-- Credit: @djinyus
-- Source: https://oeis.org/A236457 (Zhi-Wei Sun)

namespace OMA.R_oeis_a236457_R1

open OMA.S_oeis_a236457
open scoped Classical

/- Sieve each of the three values m at the threshold m^(2/5), using
integer powers for exact comparisons. A composite survivor has exactly
two prime factors d ≤ e with e² < d³. Count these pairs separately in
each coordinate. The sets may overlap, including at squares.

H1 asks only for survivors in arbitrarily distant intervals. H2-H4
ask for eventual upper bounds on three separate counts, with no
assumption of independence or uniform distribution of primes. -/

/-- The joint sieve has a nonempty interval arbitrarily far out. -/
def H1 : Prop :=
  let rough := fun m : ℕ => m ^ 2 < m.minFac ^ 5
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    ((Finset.Ioc N (2 * N)).filter fun p =>
      rough p ∧ rough (p + 2) ∧ rough (prime (p + 2) + 2)).Nonempty

/-- Fewer than one third of survivors have a balanced prime pair at p. -/
def H2 : Prop :=
  let rough := fun m : ℕ => m ^ 2 < m.minFac ^ 5
  let pair := fun m : ℕ => ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ e ^ 2 < d ^ 3 ∧ m = d * e
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let S := ((Finset.Ioc N (2 * N)).filter fun p =>
      rough p ∧ rough (p + 2) ∧ rough (prime (p + 2) + 2))
    S.Nonempty → 3 * (S.filter fun p => pair p).card < S.card

/-- Fewer than one third of survivors have a balanced prime pair at (p + 2). -/
def H3 : Prop :=
  let rough := fun m : ℕ => m ^ 2 < m.minFac ^ 5
  let pair := fun m : ℕ => ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ e ^ 2 < d ^ 3 ∧ m = d * e
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let S := ((Finset.Ioc N (2 * N)).filter fun p =>
      rough p ∧ rough (p + 2) ∧ rough (prime (p + 2) + 2))
    S.Nonempty → 3 * (S.filter fun p => pair (p + 2)).card < S.card

/-- Fewer than one third of survivors have a balanced prime pair at (prime (p + 2) + 2). -/
def H4 : Prop :=
  let rough := fun m : ℕ => m ^ 2 < m.minFac ^ 5
  let pair := fun m : ℕ => ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ e ^ 2 < d ^ 3 ∧ m = d * e
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let S := ((Finset.Ioc N (2 * N)).filter fun p =>
      rough p ∧ rough (p + 2) ∧ rough (prime (p + 2) + 2))
    S.Nonempty → 3 * (S.filter fun p => pair (prime (p + 2) + 2)).card < S.card

-- Credit: @Alewawa (semiprime_of_rough_composite)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d62659765b07b709910ca322cfbcec845b8e64d5/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- For each surviving composite the larger factor is smaller than
the smaller factor raised to 3/2. This includes equal factors. -/
theorem balanced_of_surviving {m : ℕ} (hm : 1 < m) (hr : m ^ 2 < m.minFac ^ 5)
    (hc : ¬ m.Prime) :
    ∃ d e : ℕ, d.Prime ∧ e.Prime ∧ d ≤ e ∧ e ^ 2 < d ^ 3 ∧ m = d * e := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hcub : m < m.minFac ^ 3 := by
    by_contra! h
    have le : m.minFac ^ 5 ≤ m ^ 2 := calc
      _ ≤ m.minFac ^ 6 := Nat.pow_le_pow_right hp.pos (by decide)
      _ = (m.minFac ^ 3) ^ 2 := by rw [← pow_mul]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left h 2
    exact hr.not_ge le
  obtain ⟨e, he, hle, hme⟩ := semiprime_of_rough_composite hm hc hcub
  refine ⟨m.minFac, e, hp, he, hle, ?_, hme⟩
  apply Nat.lt_of_mul_lt_mul_left (a := m.minFac ^ 2)
  calc
    m.minFac ^ 2 * e ^ 2 = m ^ 2 := by rw [← mul_pow, ← hme]
    _ < m.minFac ^ 5 := hr
    _ = m.minFac ^ 2 * m.minFac ^ 3 := by rw [← pow_add]

private lemma outside_three (S A B C : Finset ℕ)
    (ha : 3 * A.card < S.card) (hb : 3 * B.card < S.card) (hc : 3 * C.card < S.card) :
    ∃ p ∈ S, p ∉ A ∧ p ∉ B ∧ p ∉ C := by
  by_contra! none
  have sub : S ⊆ (A ∪ B) ∪ C := by
    intro p hp
    simp only [Finset.mem_union]
    by_cases h : p ∈ A
    · exact .inl (.inl h)
    by_cases k : p ∈ B
    · exact .inl (.inr k)
    exact .inr (none p hp h k)
  have := Finset.card_le_card sub
  have := Finset.card_union_le (A ∪ B) C
  have := Finset.card_union_le A B
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a236457.main := by
  intro hits left middle right
  obtain ⟨b₁, h₁⟩ := left
  obtain ⟨b₂, h₂⟩ := middle
  obtain ⟨b₃, h₃⟩ := right
  intro finite
  obtain ⟨b, bound⟩ := finite.bddAbove
  obtain ⟨N, hN, nonempty⟩ := hits (b + b₁ + b₂ + b₃ + 1)
  obtain ⟨p, hp, nx, ny, nz⟩ := outside_three _ _ _ _
    (h₁ N (by omega) nonempty) (h₂ N (by omega) nonempty) (h₃ N (by omega) nonempty)
  obtain ⟨hi, rx, ry, rz⟩ := Finset.mem_filter.mp hp
  have hn := (Finset.mem_Ioc.mp hi).1
  have hx : p.Prime := by
    by_contra hnprime
    exact nx (Finset.mem_filter.mpr ⟨hp, balanced_of_surviving (by omega) rx hnprime⟩)
  have hy : (p + 2).Prime := by
    by_contra hnprime
    exact ny (Finset.mem_filter.mpr ⟨hp, balanced_of_surviving (by omega) ry hnprime⟩)
  have hz : (prime (p + 2) + 2).Prime := by
    by_contra hnprime
    exact nz (Finset.mem_filter.mpr ⟨hp, balanced_of_surviving (by omega) rz hnprime⟩)
  have le : p ≤ b := bound (show p ∈ {x : ℕ | x.Prime ∧ (x + 2).Prime ∧
    (prime (x + 2) + 2).Prime} from ⟨hx, hy, hz⟩)
  omega

end OMA.R_oeis_a236457_R1
