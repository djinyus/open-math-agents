import OMAReductions.R_oeis_a289273_R1

/-!
# A242410 and runs of forbidden values

Pair the steps at indices 2i+3 and 2i+4. At the first step, examine only
even candidates above the previous value. At the second, examine only odd
candidates. A run counts consecutive candidates of the chosen parity,
each blocked by a term at a proper divisor of the current index.

The two hypotheses bound cumulative run lengths with different budgets.
They allow long individual runs. The proof rounds the intermediate values
in opposite directions so the rounding costs cancel across each pair.
Source: https://oeis.org/A289273 and https://oeis.org/A242410
Credit: @djinyus
-/

namespace OMA.R_oeis_a289273_R1_H2_R1

open OMA.S_oeis_a289273 Finset

/-- At odd indices, start at the least even number above the previous term. -/
def H1 : Prop :=
  ∀ (m : ℕ) (r : ℕ → ℕ),
    (∀ i < m, ∀ j < r i, ∃ d, 2 ≤ d ∧ d < 2*i+3 ∧ d ∣ 2*i+3 ∧
      a d ∣ 2 * (a (2*i+2) / 2 + 1 + j)) →
    5 * (∑ i ∈ range m, r i) ≤ 2*m

/-- At even indices, start at the least odd number above the previous term. -/
def H2 : Prop :=
  ∀ (m : ℕ) (r : ℕ → ℕ),
    (∀ i < m, ∀ j < r i, ∃ d, 2 ≤ d ∧ d < 2*i+4 ∧ d ∣ 2*i+4 ∧
      a d ∣ 2 * ((a (2*i+3) + 1) / 2 + j) + 1) →
    5 * (∑ i ∈ range m, r i) ≤ 3*m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a289273.R1.H1.lean
lemma length_seq (n : ℕ) : (seqList n).length = n := by
  induction n with
  | zero => simp [seqList]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [seqList]
    · rw [seqList, if_neg (by omega)]
      simp [ih]

lemma last_eq (n : ℕ) : (seqList n).getLastD 0 = a n := by
  have h (l : List ℕ) : l.getLastD 0 = l.getD (l.length-1) 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  rw [h, length_seq]
  rfl

lemma prefix_value {d n : ℕ} (hd : 1 ≤ d) (hle : d ≤ n) :
    (seqList n).getD (d - 1) 0 = a d := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [seqList, if_neg (by omega), List.getD_append]
    · exact ih
    · rw [length_seq]
      omega

lemma skipped {n x : ℕ} (hn : 1 ≤ n) (hl : a n < x) (hr : x < a (n+1)) :
    ∃ d, 2 ≤ d ∧ d < n+1 ∧ d ∣ n+1 ∧ a d ∣ x := by
  by_contra! h
  change x < (seqList (n+1)).getD (n+1-1) 0 at hr
  rw [seqList, if_neg (by omega), show n+1-1 = n by omega,
    List.getD_append_right _ _ _ _ (by rw [length_seq]), length_seq, Nat.sub_self,
    last_eq] at hr
  apply (not_le_of_gt hr)
  apply Nat.sInf_le
  refine ⟨hl, ?_⟩
  intro d hd h1 hne
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hpos := Nat.pos_of_dvd_of_pos hdiv (Nat.succ_pos n)
  have hle := Nat.le_of_dvd (Nat.succ_pos n) hdiv
  rw [prefix_value (by omega) (by omega)]
  exact h d (by omega) (by omega) hdiv

theorem main : H1 → H2 → OMA.R_oeis_a289273_R1.H2 := by
  intro oddSteps evenSteps
  have first : a 1 = 1 := by simp [a, seqList]
  have second : a 2 ≤ 2 := by
    by_contra! hbad
    obtain ⟨d, hd, hd', _⟩ := skipped (n := 1) (by decide) (by omega) hbad
    omega
  let r (i : ℕ) := (a (2*i+3) + 1) / 2 - (a (2*i+2) / 2 + 1)
  let s (i : ℕ) := a (2*i+4) / 2 - (a (2*i+3) + 1) / 2
  have oddSum (m : ℕ) : 5 * (∑ i ∈ range m, r i) ≤ 2*m := by
    apply oddSteps m r
    intro i _ j hj
    dsimp [r] at hj
    exact skipped (n := 2*i+2) (by omega) (by omega)
      (by rw [show 2*i+2+1 = 2*i+3 by omega]; omega)
  have evenSum (m : ℕ) : 5 * (∑ i ∈ range m, s i) ≤ 3*m := by
    apply evenSteps m s
    intro i _ j hj
    dsimp [s] at hj
    exact skipped (n := 2*i+3) (by omega) (by omega)
      (by rw [show 2*i+3+1 = 2*i+4 by omega]; omega)
  have pairs (m : ℕ) :
      a (2*m+2) / 2 ≤ 1 + m + (∑ i ∈ range m, r i) + (∑ i ∈ range m, s i) := by
    induction m with
    | zero => simp only [range_zero, sum_empty, Nat.mul_zero, zero_add, add_zero]; omega
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, show 2*(m+1)+2 = 2*m+4 by omega]
      unfold r s at *
      omega
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    omega
  let m := (n-2) / 2
  have hp := pairs m
  have he := evenSum m
  rcases show n = 2*m+2 ∨ n = 2*m+3 by dsimp [m]; omega with h | h
  · have ho := oddSum m
    rw [h]
    omega
  · have ho := oddSum (m+1)
    rw [sum_range_succ] at ho
    rw [h]
    unfold r at ho hp
    omega

end OMA.R_oeis_a289273_R1_H2_R1
