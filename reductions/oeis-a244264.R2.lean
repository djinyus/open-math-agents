import OMAStatements.S_oeis_a244264

-- Credit: @djinyus
-- Source: https://oeis.org/A244264 (Zhi-Wei Sun)

namespace OMA.R_oeis_a244264_R2

open OMA.S_oeis_a244264

/- Use the same weight for m+1 simultaneous primes and for m+2.
For a fixed pattern, an extra prime between the endpoints has only
finitely many possible offsets. If every such exceptional family has
finite mass, it cannot exhaust a family of divergent mass.

The exponent m is chosen so that counts of order X / log(X)^(m+1)
on dyadic blocks give harmonic mass, while an upper bound of order
X / log(X)^(m+2) gives summable mass. Neither estimate is assumed
in this proof beyond the two series hypotheses below. -/

/-- For each length, some pattern of power-of-two increments has
divergent weighted mass. The primes need not be consecutive. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ h : ℕ → ℕ, StrictMono h ∧ h 0 = 0 ∧
    (∀ i < m, ∃ k : ℕ, h (i + 1) - h i = 2 ^ k) ∧
    ¬ Summable ({n : ℕ | ∀ i ≤ m, (n + h i).Prime}.indicator
      (fun n => Real.log (n + 1) ^ m / (n + 1)))

/-- Upper sieve estimate in series form for any m+2 distinct offsets.
No restrictions on gap sizes or the location of extra primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ A : Finset ℕ, A.card = m + 2 →
    Summable ({n : ℕ | ∀ a ∈ A, (n + a).Prime}.indicator
      (fun n => Real.log (n + 1) ^ m / (n + 1)))

-- Credit: @perturbedmuffin (consecutive_pattern_eq_nth)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a001223.R1.lean#L34-L56 (via LTS Wiki)
theorem consecutive_pattern_eq_nth (f : ℕ → ℕ) (m : ℕ) (hf : StrictMono f)
    (hprime : ∀ i ≤ m, (f i).Prime)
    (hbetween : ∀ i < m, ∀ q, f i < q → q < f (i + 1) → ¬q.Prime) :
    ∃ k, ∀ i ≤ m, Nat.nth Nat.Prime (k + i) = f i := by
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (hprime 0 (Nat.zero_le _))
  refine ⟨k, ?_⟩
  intro i
  induction i with
  | zero => exact fun _ => hk
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hstep : f i < Nat.nth Nat.Prime (k + i + 1) := by
      rw [← hprev]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
    apply le_antisymm
    · by_contra! hlarge
      have hle : f (i + 1) ≤ Nat.nth Nat.Prime (k + i) :=
        Nat.le_nth_of_lt_nth_succ hlarge (hprime (i + 1) hi)
      exact (hf (Nat.lt_succ_self i)).not_ge (hle.trans_eq hprev)
    · by_contra! hsmall
      exact hbetween i hi _ hstep hsmall
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + i + 1))

/-- Discard a finite list of summable exceptional sets without
requiring disjointness. -/
theorem remove_exceptions {w : ℕ → ℝ} {S : Set ℕ}
    (hs : ¬ Summable (S.indicator w)) (bad : ℕ → Set ℕ) (D : Finset ℕ)
    (hb : ∀ a ∈ D, Summable ((bad a).indicator w)) :
    ¬ Summable ({n | n ∈ S ∧ ∀ a ∈ D, n ∉ bad a}.indicator w) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using hs
  | @insert a D ha ih =>
    let T := {n | n ∈ S ∧ ∀ b ∈ D, n ∉ bad b}
    have he : {n | n ∈ S ∧ ∀ b ∈ insert a D, n ∉ bad b} = T \ bad a := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_sdiff, T]
      tauto
    rw [he]
    intro h
    apply ih (fun b hmem => hb b (Finset.mem_insert_of_mem hmem))
    change Summable (T.indicator w)
    refine (h.add ((hb a (Finset.mem_insert_self _ _)).indicator T)).congr ?_
    intro n
    by_cases hT : n ∈ T <;> by_cases hB : n ∈ bad a <;>
      simp [Set.indicator, hT, hB]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244264.main := by
  classical
  intro lower upper m hm
  obtain ⟨h, inc, h0, gaps, mass⟩ := lower m hm
  let w := fun n : ℕ => Real.log (n + 1) ^ m / (n + 1)
  let S := {n : ℕ | ∀ i ≤ m, (n + h i).Prime}
  let A := (Finset.range (m + 1)).image h
  let D := Finset.range (h m) \ A
  let bad := fun d : ℕ => {n : ℕ | ∀ a ∈ insert d A, (n + a).Prime}
  have card : A.card = m + 1 := by
    unfold A
    rw [Finset.card_image_of_injective _ inc.injective, Finset.card_range]
  have small : ∀ d ∈ D, Summable ((bad d).indicator w) := by
    intro d hd
    apply upper m hm (insert d A)
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hd).2, card]
  have clean := remove_exceptions (S := S) (w := w) mass bad D small
  -- A finite set of starting indices would bound every isolated translate.
  intro finite
  obtain ⟨B, bound⟩ := finite.bddAbove
  apply clean
  apply summable_of_ne_finset_zero (s := Finset.range (Nat.nth Nat.Prime B + 1))
  intro n hn
  apply Set.indicator_of_notMem
  rintro ⟨good, avoid⟩
  have between : ∀ i < m, ∀ q, n + h i < q → q < n + h (i + 1) → ¬ q.Prime := by
    intro i hi q lo up hq
    have dlow : h i < q - n := by omega
    have dhigh : q - n < h (i + 1) := by omega
    have out : q - n ∉ A := by
      intro dh
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp dh
      rw [← hj] at dlow dhigh
      exact (Nat.not_lt_of_ge (inc.lt_iff_lt.mp dlow)) (inc.lt_iff_lt.mp dhigh)
    have mem : q - n ∈ D := Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (dhigh.trans_le (inc.monotone hi)), out⟩
    apply avoid (q - n) mem
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rwa [show n + (q - n) = q by omega]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact good j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨k, hk⟩ := consecutive_pattern_eq_nth (fun i => n + h i) m
    (fun _ _ hij => Nat.add_lt_add_left (inc hij) n) good between
  have kb : k + 1 ≤ B := by
    apply bound
    refine ⟨by omega, ?_⟩
    intro i hi
    obtain ⟨j, hj⟩ := gaps i hi
    refine ⟨j, ?_⟩
    unfold primeGapAt
    rw [show k + 1 + i = k + (i + 1) by omega, show k + (i + 1) - 1 = k + i by omega,
      hk (i + 1) hi, hk i hi.le, Nat.add_sub_add_left, hj]
  have start : Nat.nth Nat.Prime k = n := by simpa [h0] using hk 0 (Nat.zero_le _)
  have past := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k < B from kb)
  rw [start] at past
  exact hn (Finset.mem_range.mpr (past.trans_le (Nat.le_succ _)))

end OMA.R_oeis_a244264_R2
