import OMAReductions.R_oeis_a085044_R1_H3_R1

/-!
# A085044, multiples of eight, via two linear prime patterns

Source: https://oeis.org/A085044
Credit: @djinyus
Uses: #2400298, #2400302, #2400309
The pair and square-triple constructions come from
https://github.com/lefttosolve2/open-math-agents/blob/f79439df9c40b89d11e503dbeedb3addd56f6288/reductions/oeis-a085044.R3.lean
The proof below supplies admissible progressions for both constructions.
In particular, the odd divisor count case uses only linear forms.

Both inputs are special cases of Dickson's conjecture. Each includes the
local condition as a premise. The proof does not assume that condition.
An even count 2b calls for a prime q with r^b q - n also prime.
An odd count 2b - 1 forces n = a^2. Choose R = r^b, S = s^b and arrange
S P + a = R q. Then (R q)^2 - n = S P (R q + a). We need the three
linear forms P, q and R q + a to be prime together.

The construction permits an arbitrary lower bound on the witness.
-/

namespace OMA.R_oeis_a085044_R1_H3_R1_H1_R1

/-- A linear prime pair with positive slopes 1 and A. -/
def H1 : Prop := ∀ n A : ℕ, 0 < n → 0 < A →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ¬ p ∣ (z+n)*(A*z+(A-1)*n)) →
    ∀ B : ℕ, ∃ z > B, (z+n).Prime ∧ (A*z+(A-1)*n).Prime

/-- A linear prime triple with slopes S, R and R*S. -/
def H2 : Prop := ∀ a R S x y : ℕ, 0 < a → 0 < R → 0 < S → S*y+a = R*x →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ¬ p ∣ (x+S*z)*(y+R*z)*(R*(x+S*z)+a)) →
    ∀ B : ℕ, ∃ z > B, (x+S*z).Prime ∧ (y+R*z).Prime ∧ (R*(x+S*z)+a).Prime

open Nat

lemma count_power {p : ℕ} (hp : p.Prime) (b : ℕ) :
    (p^b).divisors.card = b+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma count_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using count_power hp 1

/-- An odd count forces every exponent in the prime decomposition to be even. -/
lemma square_of_odd (n : ℕ) (h : Odd n.divisors.card) : ∃ a : ℕ, n = a^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by decide⟩
  | prime_pow p e hp =>
    rw [count_power hp, Nat.odd_iff] at h
    refine ⟨p^(e/2), ?_⟩
    rw [← pow_mul, show e/2*2=e by omega]
  | coprime m n _ _ hc im in' =>
    rw [hc.card_divisors_mul, Nat.odd_mul] at h
    obtain ⟨a,ha⟩ := im h.1
    obtain ⟨b,hb⟩ := in' h.2
    exact ⟨a*b, by rw [ha,hb,mul_pow]⟩

lemma pair_local {n A : ℕ} (hn : 2 ∣ n) (ha : 0 < A) (hc : A.Coprime n)
    (p : ℕ) (hp : p.Prime) : ∃ z : ℕ, ¬ p ∣ (z+n)*(A*z+(A-1)*n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pick : ∃ u : ZMod p, u ≠ 0 ∧ (A : ZMod p)*u ≠ n := by
    by_cases h : (A : ZMod p) = n
    · have hne : (n : ZMod p) ≠ 0 := by
        intro e
        have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff A p).mp (h.trans e))
          ((ZMod.natCast_eq_zero_iff n p).mp e)
        rw [Nat.coprime_iff_gcd_eq_one.mp hc] at d
        exact hp.not_dvd_one d
      have ht : (2 : ZMod p) ≠ 0 := fun e => hne ((ZMod.natCast_eq_zero_iff n p).mpr
        (dvd_trans ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)) hn))
      refine ⟨2,ht,?_⟩
      rw [h]
      intro e
      apply hne
      linear_combination e
    · exact ⟨1,one_ne_zero,by simpa using h⟩
  obtain ⟨u,hu,hu'⟩ := pick
  let z := (u-n).val
  have hz : ((z+n : ℕ) : ZMod p) = u := by
    rw [Nat.cast_add, show (z : ZMod p) = u-n from ZMod.natCast_zmod_val _,sub_add_cancel]
  have hid : A*(z+n) = A*z+(A-1)*n+n := by
    rw [mul_add, Nat.sub_mul,one_mul,Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ ha)]
  refine ⟨z, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,hz]
  apply mul_ne_zero hu
  intro e
  apply hu'
  rw [← hz, ← Nat.cast_mul, hid, Nat.cast_add, e, zero_add]

theorem even_gap (pairs : H1) (n b B : ℕ) (hn : 0 < n) (he : 2 ∣ n) :
    ∃ k > B, k.divisors.card+2*b = (n+k).divisors.card := by
  obtain ⟨r,hr,hpr⟩ := Nat.exists_infinite_primes (n+1)
  have hc := (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hr)).pow_left b
  have ha := pow_pos hpr.pos b
  obtain ⟨z,hz,hq,hk⟩ := pairs n (r^b) hn ha (pair_local he ha hc) (B+r)
  have hqr := ((Nat.coprime_primes hpr hq).mpr (by omega)).pow_left b
  have idn : n+(r^b*z+(r^b-1)*n) = r^b*(z+n) := by
    rw [mul_add, Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left n ha
    omega
  refine ⟨_,lt_of_lt_of_le (show B < z by omega)
    ((Nat.le_mul_of_pos_left z ha).trans (Nat.le_add_right _ ((r^b-1)*n))),?_⟩
  rw [idn,hqr.card_divisors_mul,count_power hpr,count_prime hq,count_prime hk]
  omega

lemma local_point {F : Type*} [Field F] {R S a x y : F}
    (h : S*y+a = R*x)
    (hr : R = 0 → S ≠ 0 ∧ a ≠ 0)
    (hs : S = 0 → R ≠ 0 ∧ a ≠ 0 ∧ (2:F) ≠ 0)
    (h2 : (2:F) = 0 → a = 0)
    (h3 : (3:F) = 0 → R*a = 0) :
    ∃ z : F, (x+S*z)*(y+R*z)*(R*(x+S*z)+a) ≠ 0 := by
  by_cases r : R = 0
  · obtain ⟨s,ha⟩ := hr r
    have hy : y ≠ 0 := by
      intro e
      simp [r,e,ha] at h
    refine ⟨(1-x)/S, ?_⟩
    rw [mul_div_cancel₀ _ s, add_sub_cancel]
    simp [r,hy,ha]
  by_cases s : S = 0
  · obtain ⟨_,ha,two⟩ := hs s
    have hx : a = R*x := by simpa [s] using h
    have xn : x ≠ 0 := by
      intro e
      simp [e,ha] at hx
    refine ⟨(1-y)/R, ?_⟩
    rw [mul_div_cancel₀ _ r, add_sub_cancel, s, zero_mul, add_zero, ← hx,
      ← two_mul]
    exact mul_ne_zero (mul_ne_zero xn one_ne_zero) (mul_ne_zero two ha)
  have pick : ∃ u : F, u ≠ 0 ∧ R*u ≠ a ∧ R*u+a ≠ 0 := by
    by_cases ha : a = 0
    · exact ⟨1,by simp [ha,r]⟩
    have two : (2:F) ≠ 0 := fun e => ha (h2 e)
    have three : (3:F) ≠ 0 := fun e => mul_ne_zero r ha (h3 e)
    by_cases e : R = a
    · exact ⟨2,two,by intro w; apply r; linear_combination w - e,
        by intro w; apply mul_ne_zero three r; linear_combination w + e⟩
    by_cases f : R+a = 0
    · exact ⟨2,two,by intro w; apply mul_ne_zero three r; linear_combination w + f,
        by intro w; apply r; linear_combination w - f⟩
    exact ⟨1,one_ne_zero,by simpa using e,by simpa using f⟩
  obtain ⟨u,hu,hu',hu''⟩ := pick
  let z := (u-x)/S
  have he : x+S*z = u := by unfold z; rw [mul_div_cancel₀ _ s]; ring
  have hy : y+R*z ≠ 0 := by
    intro w
    apply hu'
    linear_combination S*w - R*he - h
  exact ⟨z,by rw [he]; exact mul_ne_zero (mul_ne_zero hu hy) hu''⟩


theorem admissible {R S a x y : ℕ} (h : S*y+a = R*x)
    (hrs : R.Coprime S) (hra : R.Coprime a) (hsa : S.Coprime a)
    (ha : 2 ∣ a) (h3 : 3 ∣ R*a) (p : ℕ) (hp : p.Prime) :
    ∃ z : ℕ, ¬ p ∣ (x+S*z)*(y+R*z)*(R*(x+S*z)+a) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sep {m n : ℕ} (hc : m.Coprime n) (hm : (m : ZMod p) = 0) :
      (n : ZMod p) ≠ 0 := by
    intro hn
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hm)
      ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at d
    exact hp.not_dvd_one d
  have two (he : (2 : ZMod p) = 0) : (a : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact dvd_trans ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)) ha
  have three (he : (3 : ZMod p) = 0) : (R : ZMod p)*a = 0 := by
    rw [← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact dvd_trans ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using he)) h3
  have eq : (S : ZMod p)*y+a = R*(x : ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) h
  obtain ⟨z,hz⟩ := local_point eq
    (fun e => ⟨sep hrs e,sep hra e⟩)
    (fun e => ⟨sep hrs.symm e,sep hsa e,fun t => sep hsa e (two t)⟩) two three
  refine ⟨z.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rwa [ZMod.natCast_zmod_val]

lemma intercept {R S : ℕ} (hc : R.Coprime S) (hr : 0 < R) (hs : 0 < S) (a : ℕ) :
    ∃ x y : ℕ, S*y+a = R*x := by
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder hc 0 a
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp ht
  have h : a ≡ t+S*(R*a) [MOD S] := ht'.symm.trans (by simp [Nat.ModEq])
  have le : a ≤ t+S*(R*a) := by
    calc
      a ≤ R*a := Nat.le_mul_of_pos_left _ hr
      _ ≤ S*(R*a) := Nat.le_mul_of_pos_left _ hs
      _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' le).mp h
  exact ⟨v+S*a,y,by rw [← hy, Nat.sub_add_cancel le, hv]; ring⟩


theorem patterns (a b : ℕ) (ha : 0 < a) (ea : 2 ∣ a) (hb : 0 < b) :
    ∃ r s x y : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      s^b*y+a = r^b*x ∧ ∀ p : ℕ, p.Prime →
      ∃ z : ℕ, ¬ p ∣ (x+s^b*z)*(y+r^b*z)*(r^b*(x+s^b*z)+a) := by
  have pick : ∃ r : ℕ, r.Prime ∧ r.Coprime a ∧ 3 ∣ r^b*a := by
    by_cases h : 3 ∣ a
    · obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (a+1)
      exact ⟨r,hp,hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (by omega)),
        dvd_mul_of_dvd_right h _⟩
    · exact ⟨3,Nat.prime_three,Nat.prime_three.coprime_iff_not_dvd.mpr h,
        dvd_mul_of_dvd_left (dvd_pow (dvd_refl 3) hb.ne') _⟩
  obtain ⟨r,hr,hra,h3⟩ := pick
  obtain ⟨s,hs,hsp⟩ := Nat.exists_infinite_primes (a+r+1)
  have hsa := hsp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (by omega))
  have hrs := (((Nat.coprime_primes hr hsp).mpr (by omega)).pow_left b).pow_right b
  obtain ⟨x,y,h⟩ := intercept hrs (pow_pos hr.pos b) (pow_pos hsp.pos b) a
  exact ⟨r,s,x,y,hr,hsp,by omega,h,admissible h hrs (hra.pow_left b) (hsa.pow_left b) ea h3⟩

/-- For an even square, the triple gives every positive odd difference. -/
theorem odd_gap (triples : H2) (a b B : ℕ) (ha : 0 < a) (ea : 2 ∣ a) (hb : 0 < b) :
    ∃ k > B, k.divisors.card+2*b = (a^2+k).divisors.card+1 := by
  obtain ⟨r,s,x,y,hr,hs,hrs,h,localOK⟩ := patterns a b ha ea hb
  have hrp := pow_pos hr.pos b
  have hsp := pow_pos hs.pos b
  obtain ⟨z,hz,hq,hp,ht⟩ := triples a (r^b) (s^b) x y ha hrp hsp h localOK (B+s)
  let q := x+s^b*z
  let p := y+r^b*z
  let t := r^b*q+a
  change Nat.Prime q at hq
  change Nat.Prime p at hp
  change Nat.Prime t at ht
  have lower : s^b*p+a = r^b*q := by
    calc
      _ = (s^b*y+a)+r^b*(s^b*z) := by unfold p; ring
      _ = _ := by rw [h]; unfold q; ring
  have hqz : z ≤ q := (Nat.le_mul_of_pos_left _ hsp).trans (Nat.le_add_left _ _)
  have hpz : z ≤ p := (Nat.le_mul_of_pos_left _ hrp).trans (Nat.le_add_left _ _)
  have ht' : p < t := by
    unfold t
    rw [← lower]
    have := Nat.le_mul_of_pos_left p hsp
    omega
  have idn : a^2+s^b*p*t = (r^b*q)^2 := by unfold t; rw [← lower]; ring
  have ca := ((Nat.coprime_primes hs hp).mpr (by omega)).pow_left b
  have cb := (((Nat.coprime_primes hs ht).mpr (by omega)).pow_left b).mul_left
    ((Nat.coprime_primes hp ht).mpr ht'.ne)
  have cc := (((Nat.coprime_primes hr hq).mpr (by omega)).pow_left (b*2)).pow_right 2
  refine ⟨s^b*p*t,?_,?_⟩
  · have := Nat.le_mul_of_pos_left t (Nat.mul_pos hsp hp.pos)
    omega
  · rw [idn,mul_pow,← pow_mul,cc.card_divisors_mul,cb.card_divisors_mul,ca.card_divisors_mul,
      count_power hr,count_power hq,count_power hs,count_prime hp,count_prime ht]
    omega

/-- The two prime patterns give unbounded witnesses for every positive even input. -/
theorem unbounded (pairs : H1) (triples : H2) (n B : ℕ) (hn : 0 < n) (he : 2 ∣ n) :
    ∃ k > B, n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  rcases Nat.even_or_odd n.divisors.card with ⟨b,hb⟩ | ho
  · obtain ⟨k,hk,h⟩ := even_gap pairs n b B hn he
    exact ⟨k,hk,by omega⟩
  · obtain ⟨a,rfl⟩ := square_of_odd n ho
    have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    have ea := Nat.prime_two.dvd_of_dvd_pow he
    obtain ⟨v,hv⟩ := ho
    obtain ⟨k,hk,h⟩ := odd_gap triples a (v+1) B ha ea (Nat.succ_pos _)
    exact ⟨k,hk,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H3_R1.H1 := by
  intro pairs triples n hn he
  obtain ⟨k,hk,h⟩ := unbounded pairs triples n 0 hn (dvd_trans (by decide : 2 ∣ 8) he)
  exact ⟨n,k,1,by simp,by rw [mul_one]; exact Nat.succ_le_of_lt hk,Nat.coprime_one_right _,Nat.coprime_one_right _,
    Nat.coprime_one_right _,h⟩

end OMA.R_oeis_a085044_R1_H3_R1_H1_R1
