import OMAReductions.R_oeis_a289273_R1

/-!
Shorter proof by @djinyus, adapting the prime witness of @faddat.
Source: https://lefttosolve.com/r/22933#proofs/oeis-a289273.R1.H1.lean
The last term itself bounds all preceding terms. Maintaining that bound
alongside the index bound avoids estimating the sum of the list.
-/

open OMA.S_oeis_a289273

theorem OMA.solution : OMA.R_oeis_a289273_R1.H1 := by
  let P (n : ℕ) := (seqList n).length = n ∧
    ∀ i < n, i+1 ≤ (seqList n).getD i 0 ∧ (seqList n).getD i 0 ≤ a n
  have step (n : ℕ) (hn : 1 ≤ n) (h : P n) : a n < a (n+1) := by
    have last : (seqList n).getLastD 0 = a n := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD,
        h.1]
      rfl
    have aux (s : Set ℕ) (ne : s.Nonempty) (lt : ∀ x ∈ s, a n < x) :
        a n < sInf s := lt _ (Nat.sInf_mem ne)
    unfold a at *
    rw [seqList, if_neg (by omega), Nat.add_sub_cancel,
      List.getD_append_right _ _ _ _ (by rw [h.1]), h.1, Nat.sub_self,
      List.getD_cons_zero, last]
    apply aux
    · obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (a n+1)
      refine ⟨p,hp,?_⟩
      intro d hd h1 h2 hdv
      have dv := (Nat.mem_divisors.mp hd).1
      have := Nat.pos_of_dvd_of_pos dv (by omega)
      have := Nat.le_of_dvd (by omega) dv
      obtain ⟨lo,hi⟩ := h.2 (d-1) (by omega)
      rcases prime.eq_one_or_self_of_dvd _ hdv with e | e <;> omega
    · exact fun _ hx => hx.1
  have inv (n : ℕ) (hn : 1 ≤ n) : P n := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨rfl,fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact ⟨le_rfl, le_rfl⟩
    | succ n hn ih =>
      have lt := step n hn ih
      have lb := (ih.2 (n-1) (by omega)).1
      change n-1+1 ≤ a n at lb
      refine ⟨by rw [seqList, if_neg (by omega), List.length_append, ih.1]; rfl,?_⟩
      intro i hi
      by_cases h : i < n
      · rw [seqList, if_neg (by omega), List.getD_append _ _ _ _ (by rw [ih.1]; exact h)]
        exact ⟨(ih.2 i h).1,(ih.2 i h).2.trans lt.le⟩
      · have : i = n := by omega
        subst i
        change n+1 ≤ a (n+1) ∧ a (n+1) ≤ a (n+1)
        omega
  exact fun n hn => step n hn (inv n hn)
