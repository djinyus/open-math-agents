/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @trnorga (upstream commit aae9e7b04a6f80dcea4cf26e302ca71f9c6cc4c1).
Proof from @bufoproover (PR #187814, commit 3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf).
Source: https://github.com/bufoproover/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/oeis-a236024.lean
Adapted from @deetilya's merged proof in lefttosolve2/open-math-agents.
Changes by @djinyus: use one dominating square for both implications and compare 10
only with its neighboring prime squares. Simplify the divisor bounds.
-/

import OMAStatements.S_oeis_a236024

namespace GammaProof
open OMA.S_oeis_a236024 Real
open ArithmeticFunction (sigma sigma_pos sigma_zero_apply sigma_one_apply sigma_eq_sum_div sigma_zero_apply_prime_pow sigma_one_apply_prime_pow)

noncomputable def gammaDeviation (n : ℕ) : ℝ :=
  Real.logb 2 ((n : ℝ) + 1) -
    Real.logb (↑(ArithmeticFunction.sigma 0 n) : ℝ)
      (↑(ArithmeticFunction.sigma 1 n) : ℝ)

lemma gamma_eq (n : ℕ) : gamma n = gammaDeviation n := by
  simp only [gamma, gammaDeviation, Real.logb, sigma_zero_apply, sigma_one_apply,
    OMA.S_oeis_a236024.sigma, tau]

lemma comp_sq {p : ℕ} (hp : p.Prime) : IsComposite (p^2) := by
  have h := hp.one_lt
  constructor
  · nlinarith
  · rw [pow_two]
    exact Nat.not_prime_of_mul_eq rfl hp.ne_one hp.ne_one

lemma tau_bound {n : ℕ} (hn : IsComposite n)
    (hs : ¬ ∃ p : ℕ, p.Prime ∧ n = p^2) : 4 ≤ sigma 0 n := by
  obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by have := hn.1; omega)
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! h
    interval_cases q
    · simp [IsComposite] at hn
    · exact hn.2 (by simpa using hp)
  have hpq : p ≠ q := by
    rintro rfl
    exact hs ⟨p, hp, (pow_two p).symm⟩
  have h := hn.1
  have hpN : p < p*q := by nlinarith
  have hqN : q < p*q := by nlinarith
  rw [sigma_zero_apply]
  have hsub : ({1, p, q, p*q} : Finset ℕ) ⊆ (p*q).divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, show p*q ≠ 0 by omega]
  have hc := Finset.card_le_card hsub
  simpa [show 1 ≠ p by omega, show 1 ≠ q by omega, show 1 ≠ p*q by omega, hpq,
    hpN.ne, hqN.ne, Finset.card_insert_of_notMem] using hc

lemma sig_bound {n : ℕ} (hn : 0 < n) : 2 * sigma 1 n ≤ sigma 0 n * (n+1) := by
  have h := sigma_eq_sum_div 1 n
  simp only [pow_one] at h
  calc
    2 * sigma 1 n = ∑ d ∈ n.divisors, (d + n/d) := by
      rw [Finset.sum_add_distrib, ← sigma_one_apply, ← h, two_mul]
    _ ≤ ∑ _d ∈ n.divisors, (n+1) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have he : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hqpos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      nlinarith
    _ = _ := by simp [sigma_zero_apply]

lemma ltwo : 0 < log 2 := log_pos (by norm_num)

lemma lower {n : ℕ} (hn : 1 < n) (ht : 4 ≤ sigma 0 n) :
    log ((n : ℝ)+1) - log 2 ≤ 2 * (log 2 * gammaDeviation n) := by
  let a : ℝ := sigma 0 n
  let b : ℝ := sigma 1 n
  let x : ℝ := (n : ℝ)+1
  have ha : 4 ≤ a := by dsimp [a]; exact_mod_cast ht
  have hb : 0 < b := by dsimp [b]; exact_mod_cast sigma_pos 1 n (by omega)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ n+1 by omega)
  have hla : 2 * log 2 ≤ log a := by
    have he := log_le_log (show 0 < (2 : ℝ)^2 by norm_num) (show (2 : ℝ)^2 ≤ a by norm_num; exact ha)
    rwa [log_pow, Nat.cast_ofNat] at he
  have hla0 : 0 < log a := by linarith [ltwo]
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hsig : 2*b ≤ a*x := by dsimp [a,b,x]; exact_mod_cast sig_bound (show 0 < n by omega)
  have he := log_le_log (mul_pos (show 0 < (2 : ℝ) by norm_num) hb) hsig
  rw [log_mul (by norm_num) hb.ne', log_mul ha0.ne' hx0.ne'] at he
  have hd : log b / log a ≤ 1 + (log x - log 2) / log a := by
    apply (div_le_iff₀ hla0).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hla0.ne']
    linarith
  have hm := mul_le_mul_of_nonneg_left hd ltwo.le
  have hw : log 2 / log a ≤ 1/2 := (div_le_iff₀ hla0).2 (by linarith)
  have hz := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (log_le_log (by norm_num) hx))
  have hg : log 2 * gammaDeviation n = log x - log 2 * (log b / log a) := by
    change log 2 * (log x / log 2 - log b / log a) = _
    rw [mul_sub, show log 2 * (log x / log 2) = log x by field_simp [ltwo.ne']]
  change log x - log 2 ≤ _
  rw [hg]
  have heq : log 2 * (1 + (log x - log 2) / log a) = log 2 + (log 2 / log a) * (log x - log 2) := by ring
  rw [heq] at hm
  linarith only [hm, hz]

lemma lsq {p : ℕ} (hp : p.Prime) :
    gammaDeviation (p^2) = log ((p : ℝ)^2 + 1) / log 2 - log ((p : ℝ)^2+p+1) / log 3 := by
  simp [gammaDeviation, logb, sigma_zero_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ, add_comm, add_assoc]

lemma mono_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    gammaDeviation (p^2) < gammaDeviation (q^2) := by
  let a : ℝ := p
  let b : ℝ := q
  have ha : 1 < a := by dsimp [a]; exact_mod_cast hp.one_lt
  have hab : a < b := by dsimp [a,b]; exact_mod_cast hpq
  have h3 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have haz : 0 < a := by linarith
  have hbz : 0 < b := by linarith
  have h1 : log (a^2+1) < log (b^2+1) := log_lt_log (by positivity) (by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < a+b by positivity)])
  have H : (a^2+1)*(b^2+b+1) ≤ (b^2+1)*(a^2+a+1) := by
    have h : 0 ≤ a*b-1 := by nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ b-1 by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) h]
  have hh := log_le_log (show 0 < (a^2+1)*(b^2+b+1) by positivity) H
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hh
  have hd := div_lt_div_of_pos_left (sub_pos.mpr h1) ltwo h3
  have hh' : (log (b^2+b+1) - log (a^2+a+1)) / log 3 ≤
      (log (b^2+1) - log (a^2+1)) / log 3 :=
    div_le_div_of_nonneg_right (by linarith only [hh]) (ltwo.trans h3).le
  rw [lsq hp, lsq hq]
  change log (a^2+1) / log 2 - log (a^2+a+1) / log 3 < log (b^2+1) / log 2 - log (b^2+b+1) / log 3
  rw [sub_div, sub_div] at hd
  rw [sub_div, sub_div] at hh'
  linarith

lemma upper {p : ℕ} (hp : p.Prime) :
    8 * (log 2 * gammaDeviation (p^2)) ≤ 3 * log ((p : ℝ)^2+1) := by
  let x : ℝ := (p : ℝ)^2+1
  let y : ℝ := (p : ℝ)^2+p+1
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hx : 0 < log x := log_pos (by dsimp [x]; linarith only [pow_pos hp0 2])
  have he := log_lt_log (show 0 < (3:ℝ)^5 by norm_num) (show (3:ℝ)^5 < 2^8 by norm_num)
  simp only [log_pow, Nat.cast_ofNat] at he
  have hd : (5:ℝ)/8 ≤ log 2 / log 3 := (le_div_iff₀ h3).2 (by linarith)
  have hy : log x ≤ log y := log_le_log (by dsimp [x]; positivity) (by dsimp [x,y]; linarith)
  have hm := mul_le_mul hd hy hx.le (div_nonneg ltwo.le h3.le)
  rw [lsq hp]
  change 8 * (log 2 * (log x / log 2 - log y / log 3)) ≤ 3 * log x
  rw [mul_sub, show log 2 * (log x / log 2) = log x by field_simp [ltwo.ne']]
  rw [show log 2 * (log y / log 3) = log 2 / log 3 * log y by ring]
  linarith only [hm]

lemma compare_pw {p n : ℕ} (hp : p.Prime) (hn : IsComposite n)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ n = q^2)
    (hh : 16*(p^2+1)^3 < (n+1)^4) : gammaDeviation (p^2) < gammaDeviation n := by
  have hh' : (16:ℝ)*((p:ℝ)^2+1)^3 < ((n:ℝ)+1)^4 := by exact_mod_cast hh
  have he := log_lt_log (by positivity) hh'
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow,
    show (16:ℝ) = 2^4 by norm_num, log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  by_contra! hc
  have hc' := mul_le_mul_of_nonneg_left hc ltwo.le
  linarith only [he, hc', lower hn.1 (tau_bound hn hs), upper hp]

lemma mid {n : ℕ} (hn : 75 ≤ n) (hN : n < 1024) :
    ∃ p : ℕ, p.Prime ∧ n < p^2 ∧ 16*(p^2+1)^3 < (n+1)^4 := by
  by_cases h1 : n < 121
  · exact ⟨11, by decide, h1, (by decide : 16*(11^2+1)^3 < (75+1)^4).trans_le (Nat.pow_le_pow_left (by omega) 4)⟩
  by_cases h2 : n < 169
  · exact ⟨13, by decide, h2, (by decide : 16*(13^2+1)^3 < (121+1)^4).trans_le (Nat.pow_le_pow_left (by omega) 4)⟩
  by_cases h3 : n < 361
  · exact ⟨19, by decide, h3, (by decide : 16*(19^2+1)^3 < (169+1)^4).trans_le (Nat.pow_le_pow_left (by omega) 4)⟩
  by_cases h4 : n < 841
  · exact ⟨29, by decide, h4, (by decide : 16*(29^2+1)^3 < (361+1)^4).trans_le (Nat.pow_le_pow_left (by omega) 4)⟩
  exact ⟨37, by decide, by omega, (by decide : 16*(37^2+1)^3 < (841+1)^4).trans_le (Nat.pow_le_pow_left (by omega) 4)⟩

lemma big {n : ℕ} (hn : 1024 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p^2 ∧ 16*(p^2+1)^3 < (n+1)^4 := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n.sqrt (Nat.sqrt_pos.mpr (by omega)).ne'
  refine ⟨p, hp, Nat.sqrt_lt'.mp hlo, ?_⟩
  have hpow := Nat.pow_le_pow_left hhi 2
  have hsq := Nat.sqrt_le' n
  have hle : p^2+1 ≤ 4*(n+1) := by nlinarith
  calc
    16*(p^2+1)^3 ≤ 16*(4*(n+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 1024 * (n+1)^3 := by ring
    _ < (n+1)*(n+1)^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n+1)^4 := by ring

def bin (n : ℕ) := (n ^ 128).log2

lemma bin_bounds {n : ℕ} (hn : 0 < n) :
    (bin n : ℝ) ≤ 128 * log n / log 2 ∧ 128 * log n / log 2 < (bin n : ℝ)+1 := by
  have h1 : 2 ^ bin n ≤ n^128 := Nat.log2_self_le (by positivity)
  have h2 : n^128 < 2 ^ (bin n+1) := Nat.lt_log2_self
  have h1' := log_le_log (show 0 < (2:ℝ)^bin n by positivity) (show (2:ℝ)^bin n ≤ (n:ℝ)^128 by exact_mod_cast h1)
  have h2' := log_lt_log (show 0 < (n:ℝ)^128 by positivity) (show (n:ℝ)^128 < (2:ℝ)^(bin n+1) by exact_mod_cast h2)
  rw [le_div_iff₀ ltwo, div_lt_iff₀ ltwo]
  simpa only [log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using And.intro h1' h2'

def cert (m n : ℕ) : Prop :=
  let a := bin (sigma 0 m) + 1
  let b := bin (sigma 0 n)
  0 < bin (sigma 0 m) ∧ 0 < b ∧
  (bin (m+1)+1)*a*b + 128*(bin (sigma 1 n)+1)*a < (bin (n+1))*a*b + 128*(bin (sigma 1 m))*b

instance (m n : ℕ) : Decidable (cert m n) := by unfold cert; infer_instance

lemma bin_gamma {n : ℕ} (hn : 0 < n) (ht : 0 < bin (sigma 0 n)) :
    (bin (n+1) : ℝ)/128 - ((bin (sigma 1 n) : ℝ)+1)/(bin (sigma 0 n) : ℝ) ≤ gammaDeviation n ∧
    gammaDeviation n ≤ ((bin (n+1) : ℝ)+1)/128 - (bin (sigma 1 n) : ℝ)/((bin (sigma 0 n) : ℝ)+1) := by
  let t := sigma 0 n
  let s := sigma 1 n
  have ha := bin_bounds (show 0 < n+1 by omega)
  have hb := bin_bounds (sigma_pos 0 n hn.ne')
  have hc := bin_bounds (sigma_pos 1 n hn.ne')
  let a := 128 * log ((n+1 : ℕ) : ℝ) / log 2
  let b := 128 * log (t : ℝ) / log 2
  let c := 128 * log (s : ℝ) / log 2
  change (bin (n+1) : ℝ) ≤ a ∧ a < (bin (n+1) : ℝ)+1 at ha
  change (bin t : ℝ) ≤ b ∧ b < (bin t : ℝ)+1 at hb
  change (bin s : ℝ) ≤ c ∧ c < (bin s : ℝ)+1 at hc
  have ht' : 0 < (bin t : ℝ) := by dsimp [t]; exact_mod_cast ht
  have hbp := ht'.trans_le hb.1
  have hcp : 0 ≤ c := (Nat.cast_nonneg _).trans hc.1
  have hratio1 : (bin s : ℝ)/((bin t : ℝ)+1) ≤ c/b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbp hb.2.le |>.trans (div_le_div_of_nonneg_right hc.1 hbp.le)
  have hratio2 : c/b ≤ ((bin s : ℝ)+1)/(bin t : ℝ) :=
    div_le_div_of_nonneg_left hcp ht' hb.1 |>.trans (div_le_div_of_nonneg_right hc.2.le ht'.le)
  have hg : gammaDeviation n = a/128 - c/b := by
    have hlog : 0 < log (t : ℝ) := by
      have H : 0 < 128 * log (t : ℝ) := by
        simpa only [zero_mul] using (lt_div_iff₀ ltwo).mp hbp
      linarith
    unfold gammaDeviation logb
    dsimp [a,b,c,s,t]
    push_cast
    field_simp [ltwo.ne', show log (sigma 0 n : ℝ) ≠ 0 from hlog.ne']
   
  rw [hg]
  constructor <;> linarith only [ha.1, ha.2, hratio1, hratio2]

lemma cert_sound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : cert m n) : gammaDeviation m < gammaDeviation n := by
  rcases h with ⟨hmt,hnt,h⟩
  refine (bin_gamma hm hmt).2.trans_lt (?_ : _ < _ ) |>.trans_le (bin_gamma hn hnt).1
  let a : ℝ := (bin (sigma 0 m) : ℝ)+1
  let b : ℝ := bin (sigma 0 n)
  let u : ℝ := (bin (m+1) : ℝ)+1
  let v : ℝ := bin (n+1)
  let s : ℝ := bin (sigma 1 m)
  let t : ℝ := (bin (sigma 1 n) : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hnt
  have hi : u*a*b + 128*t*a < v*a*b + 128*s*b := by dsimp [a,b,u,v,s,t]; exact_mod_cast h
  change u/128 - s/a < v/128 - t/b
  field_simp [ha.ne',hb.ne']
  nlinarith only [hi]

def smallPrime (n : ℕ) : ℕ := if n < 9 then 3 else if n < 25 then 5 else if n < 49 then 7 else 11

lemma small_spec {n : ℕ} (h : n < 75) : (smallPrime n).Prime ∧ n < (smallPrime n)^2 := by
  unfold smallPrime
  split_ifs <;> constructor <;> first | decide | omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma finite_left (n : ℕ) (h : n < 75) (hc : 1 < n) (hn : ¬ n.Prime)
    (he : n ≠ 4 ∧ n ≠ 9 ∧ n ≠ 10 ∧ n ≠ 25 ∧ n ≠ 49) : cert ((smallPrime n)^2) n := by
  interval_cases n <;> first | (exfalso; revert hc hn he; decide) | decide


/-- Every composite outside the proposed record set is beaten by a larger prime square. -/
lemma dominate {n : ℕ} (hn : IsComposite n) (ht : n ≠ 10)
    (hs : ¬ ∃ p : ℕ, p.Prime ∧ n = p^2) :
    ∃ p : ℕ, p.Prime ∧ n < p^2 ∧ gammaDeviation (p^2) < gammaDeviation n := by
  by_cases h : n < 75
  · have he : n ≠ 4 ∧ n ≠ 9 ∧ n ≠ 10 ∧ n ≠ 25 ∧ n ≠ 49 :=
      ⟨fun e => hs ⟨2, by decide, e⟩, fun e => hs ⟨3, by decide, e⟩, ht,
        fun e => hs ⟨5, by decide, e⟩, fun e => hs ⟨7, by decide, e⟩⟩
    obtain ⟨hp, hl⟩ := small_spec h
    exact ⟨_, hp, hl, cert_sound (by omega) (by have := hn.1; omega)
      (finite_left n h hn.1 hn.2 he)⟩
  obtain ⟨p, hp, hl, hpow⟩ := if hN : n < 1024 then mid (by omega) hN else big (n := n) (by omega)
  exact ⟨p, hp, hl, compare_pw hp hn hs hpow⟩

-- Only the neighbors of 10 need explicit certificates.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma ordered {n m : ℕ} (hlt : n < m)
    (hn : n = 10 ∨ ∃ p : ℕ, p.Prime ∧ n = p^2)
    (hm : m = 10 ∨ ∃ q : ℕ, q.Prime ∧ m = q^2) :
    gammaDeviation n < gammaDeviation m := by
  rcases hn with rfl | ⟨p, hp, rfl⟩ <;> rcases hm with rfl | ⟨q, hq, rfl⟩
  · omega
  · have h : 5 ≤ q := by
      by_contra! h
      have : q = 4 := by nlinarith
      subst q
      exact (by decide : ¬ Nat.Prime 4) hq
    have hc : gammaDeviation 10 < gammaDeviation (5^2) := cert_sound (by decide) (by decide) (by decide)
    rcases h.eq_or_lt with rfl | h
    · exact hc
    · exact hc.trans (mono_sq (by decide) hq h)
  · have h : p ≤ 3 := by nlinarith
    have hc : gammaDeviation (3^2) < gammaDeviation 10 := cert_sound (by decide) (by decide) (by decide)
    rcases h.eq_or_lt with rfl | h
    · exact hc
    · exact (mono_sq hp (by decide) h).trans hc
  · exact mono_sq hp hq (by nlinarith)

end GammaProof

open OMA.S_oeis_a236024 GammaProof

theorem OMA.solution : type_of% @OMA.S_oeis_a236024.main := by
  intro n
  constructor
  · intro hr
    by_contra h
    obtain ⟨p, hp, hlt, hg⟩ := dominate hr.1 (fun e => h (.inl e)) (fun e => h (.inr e))
    exact (not_lt_of_ge hlt.le) (hr.2 _ (comp_sq hp) (by simpa only [gamma_eq] using hg))
  · intro hn
    refine ⟨?_, fun m hm h => ?_⟩
    · rcases hn with rfl | ⟨p, hp, rfl⟩
      · exact ⟨by decide, by decide⟩
      · exact comp_sq hp
    rw [gamma_eq, gamma_eq] at h
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact lt_irrefl _ h
    by_cases hgood : m = 10 ∨ ∃ p : ℕ, p.Prime ∧ m = p^2
    · exact (ordered hlt hn hgood).not_ge h.le
    obtain ⟨p, hp, hmp, hg⟩ := dominate hm (fun e => hgood (.inl e)) (fun e => hgood (.inr e))
    exact (ordered (hlt.trans hmp) hn (.inr ⟨p, hp, rfl⟩)).not_ge (hg.trans h).le
