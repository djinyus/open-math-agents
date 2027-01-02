import OMAReductions.R_oeis_a306383_R2

/-!
Source: https://oeis.org/A306383
Credit: @djinyus, building on @StarrySky123123's R2 and @azmiozgen's statement.

Write 8n+3 = b²a with a squarefree. The completed square t = 4s+3
puts the equation on t² + 32m = 3(8n+3). The cone 64m ≤ (t-3)² is
stable under (t,m) ↦ (bt,b²m). Work at squarefree level whenever
possible, choosing the class of t modulo four before scaling.

The two remaining nonvanishing estimates use the signed difference
of divisor counts in classes 1 and 2 modulo three. An odd valuation
at an inert prime kills that difference by multiplicativity.
-/

namespace OMA.R_oeis_a306383_R2_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private theorem character_mul (x y : ℕ) :
    (if x*y%3 = 1 then (1:ℤ) else if x*y%3 = 2 then -1 else 0) =
    (if x%3 = 1 then (1:ℤ) else if x%3 = 2 then -1 else 0) *
    (if y%3 = 1 then (1:ℤ) else if y%3 = 2 then -1 else 0) := by
  rw [Nat.mul_mod]
  have hx := Nat.mod_lt x (by decide : 0 < 3)
  have hy := Nat.mod_lt y (by decide : 0 < 3)
  interval_cases x%3 <;> interval_cases y%3 <;> decide

theorem divisor_test (m : ℕ)
    (h : (∑ d ∈ m.divisors, if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0) ≠ 0)
    (p : ℕ) (hp : p.Prime) (hr : p%3 = 2) : Even (padicValNat p m) := by
  let : Fact p.Prime := ⟨hp⟩
  let f : ArithmeticFunction ℤ :=
    ⟨fun d => if d%3 = 1 then 1 else if d%3 = 2 then -1 else 0, by decide⟩
  have mul (x y : ℕ) : f (x*y) = f x * f y := character_mul x y
  have hf : f.IsMultiplicative := ⟨by decide, fun {_ _} _ => mul _ _⟩
  have hpv : f p = -1 := by
    change (if p%3 = 1 then (1:ℤ) else if p%3 = 2 then -1 else 0) = -1
    simp [hr]
  have vanish (j : ℕ) : ∑ i ∈ Finset.range (2*j+1+1), f (p^i) = 0 := by
    induction j with
    | zero => simp [Finset.sum_range_succ, hpv, hf.map_one]
    | succ j ih =>
      rw [show 2*(j+1)+1+1 = 2*j+1+1+1+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, pow_succ p (2*j+1+1), mul, hpv]
      ring
  by_contra hn
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  let k := padicValNat p m
  obtain ⟨q,hq⟩ : p^k ∣ m := pow_padicValNat_dvd
  have cop : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨u,hu⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hm
    exact ⟨u, by rw [pow_succ, mul_assoc, ← hu]; exact hq⟩
  have kill : (f * (↑ζ : ArithmeticFunction ℤ)) (p^k) = 0 := by
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp hn
    rw [show k = 2*j+1 from hj]
    exact vanish j
  apply h
  change (∑ d ∈ m.divisors, f d) = 0
  rw [← coe_mul_zeta_apply, hq,
    (hf.mul isMultiplicative_zeta.natCast).map_mul_of_coprime (cop.pow_left k),
    kill, zero_mul]

/-- Both orientations at squarefree levels above the cutoff. -/
def H1 : Prop :=
  ∀ a : ℕ, Squarefree a → a%8 = 3 → 33554435 ≤ a →
    ∀ r : ℕ, (r = 1 ∨ r = 3) →
      (∑ t ∈ Finset.range (3*a+1),
        let m := (3*a-t^2)/32
        if t%4 = r ∧ 3 ≤ t ∧ t^2 + 32*m = 3*a ∧ 64*m ≤ (t-3)^2 then
          ∑ d ∈ m.divisors, if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
        else 0) ≠ 0

/-- The remaining finitely many squarefree kernels, with unbounded square factors. -/
def H2 : Prop :=
  ∀ a b : ℕ, Squarefree a → a%8 = 3 → a < 33554435 →
    b%2 = 1 → 33554435 ≤ b^2*a →
      (∑ t ∈ Finset.range (3*(b^2*a)+1),
        let m := (3*(b^2*a)-t^2)/32
        if t%4 = 3 ∧ 3 ≤ t ∧ t^2 + 32*m = 3*(b^2*a) ∧ 64*m ≤ (t-3)^2 then
          ∑ d ∈ m.divisors, if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
        else 0) ≠ 0

theorem extract (A r : ℕ) (h :
      (∑ t ∈ Finset.range (3*A+1),
        let m := (3*A-t^2)/32
        if t%4 = r ∧ 3 ≤ t ∧ t^2 + 32*m = 3*A ∧ 64*m ≤ (t-3)^2 then
          ∑ d ∈ m.divisors, if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
        else 0) ≠ 0) :
    ∃ t m : ℕ, t%4 = r ∧ 3 ≤ t ∧ t^2 + 32*m = 3*A ∧ 64*m ≤ (t-3)^2 ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (padicValNat p m) := by
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only at ht
  split at ht
  · rename_i he
    exact ⟨t, _, he.1, he.2.1, he.2.2.1, he.2.2.2, divisor_test _ ht⟩
  · exact (ht rfl).elim

theorem scale (A b t m : ℕ) (hb : b%2 = 1) (hr : (b*t)%4 = 3) (_ht : 3 ≤ t)
    (he : t^2 + 32*m = 3*A) (hc : 64*m ≤ (t-3)^2)
    (hp : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (padicValNat p m)) :
    ∃ s M : ℕ, 3*(b^2*A) = (4*s+3)^2 + 32*M ∧ 4*M ≤ s^2 ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (padicValNat p M) := by
  let s := b*t/4
  have hs : b*t = 4*s+3 := by unfold s; omega
  refine ⟨s,b^2*m,?_,?_,?_⟩
  · rw [← hs]
    rw [show 3*(b^2*A) = b^2*(3*A) by ring, ← he]
    ring
  · have hs' : b*(t-3) ≤ 4*s := by rw [Nat.mul_sub]; omega
    have h := (Nat.mul_le_mul_left (b^2) hc).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hs' 2 : b^2 * (t-3)^2 ≤ (4*s)^2)
    nlinarith only [h]
  · intro p hprime hres
    let : Fact p.Prime := ⟨hprime⟩
    by_cases hz : m = 0
    · simp [hz]
    rw [padicValNat.mul (pow_ne_zero 2 (by omega : b ≠ 0)) hz, padicValNat.pow]
    exact (even_two.mul_right _).add (hp p hprime hres)

theorem main : H1 → H2 → OMA.R_oeis_a306383_R2.H1 := by
  intro hbig hsmall n hn
  obtain ⟨a,b,he,ha⟩ := Nat.sq_mul_squarefree (8*n+3)
  have mod8 : ((b%8)^2 * (a%8))%8 = 3 := by
    rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.pow_mod,
      ← Nat.mul_mod, he]
    omega
  have hh : b%2 = 1 ∧ a%8 = 3 := by
    have hu := Nat.mod_lt b (by decide : 0 < 8)
    have hv := Nat.mod_lt a (by decide : 0 < 8)
    have hu' : b%2 = (b%8)%2 := by omega
    rw [hu']
    have table : ∀ i j : Fin 8, (i.val^2*j.val)%8 = 3 →
        i.val%2 = 1 ∧ j.val = 3 := by decide
    exact table ⟨_,hu⟩ ⟨_,hv⟩ mod8
  have aux : ∃ s M : ℕ, 3*(8*n+3) = (4*s+3)^2 + 32*M ∧ 4*M ≤ s^2 ∧
      ∀ p : ℕ, p.Prime → p%3 = 2 → Even (padicValNat p M) := by
    by_cases h : 33554435 ≤ a
    · have hres : b%4 = 1 ∨ b%4 = 3 := by omega
      obtain ⟨t,m,hr,ht,eq,cone,ev⟩ := extract a (4-b%4) (hbig a ha hh.2 h _ (by omega))
      rw [← he]
      have hbt : b*t%4 = 3 := by
        rw [Nat.mul_mod, hr]
        rcases hres with u|u <;> rw [u]
      exact scale a b t m hh.1 hbt ht eq cone ev
    · have low := hsmall a b ha hh.2 (by omega) hh.1 (by omega)
      obtain ⟨t,m,hr,ht,eq,cone,ev⟩ := extract (b^2*a) 3 low
      have u := scale (b^2*a) 1 t m (by decide) (by simpa using hr) ht eq cone ev
      simpa only [one_pow, one_mul, he] using u
  obtain ⟨s,M,eq,cone,ev⟩ := aux
  have id : 3*n = 2*s^2+4*M+3*s := by nlinarith only [eq]
  refine ⟨s,M,id,cone,by omega,?_⟩
  intro p h
  exact ev p (Nat.mem_primeFactors.mp h).1

end OMA.R_oeis_a306383_R2_H1_R1
