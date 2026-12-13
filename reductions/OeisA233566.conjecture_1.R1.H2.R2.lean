import OMAReductions.R_OeisA233566_conjecture_1_R1
import Mathlib.Algebra.Field.ZMod

/-!
# A233566, a quadratic prime-value criterion for the open tail

Credit: @djinyus
Source: https://oeis.org/A233566

Take p = n - cq with q prime above 3. For c = 1,2,4,6 the value of
φ(cq) is b(q-1), with b respectively 1,1,2,2. The quadratic in q
has discriminant b²(n-c)² - 4bc. We prove that it lies between
consecutive squares and that for each prime modulus a single residue
avoids zero for all three forms.

H1 is established in this file. H2 and H3 are open prime-value
conditions. Even n use c=1. For odd n use c=2 except when n is 5
modulo 6. In that last class neither c=4 nor c=6 suffices alone,
as illustrated by n=10661 and n=10397, respectively.
-/

namespace OMA.R_OeisA233566_conjecture_1_R1_H2_R2

def H1 : Prop := ∀ n c b : ℕ, 10000 < n → c ∣ 12 → 0 < b → b ≤ 2 →
    n%2 ≠ c%2 → (n%3 ≠ c%3 ∨ (c = 1 ∧ b = 1)) →
    (¬ IsSquare (((b : ℤ)*((n : ℤ)-c))^2 - 4*b*c)) ∧
    ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
      t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)*b*(t-1)-1 ≠ 0

def H2 : Prop := ∀ n c : ℕ, 10000 < n →
    ((n%2 = 0 ∧ c = 1) ∨ (n%2 = 1 ∧ n%3 ≠ 2 ∧ c = 2)) →
    (¬ IsSquare (((n : ℤ)-c)^2 - 4*c)) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
      t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)*(t-1)-1 ≠ 0) →
    ∃ p q : ℕ, 3 < q ∧ q.Prime ∧ p.Prime ∧ p+c*q = n ∧
      (p*(q-1)-1).Prime

def H3 : Prop := ∀ n : ℕ, 10000 < n → n%6 = 5 →
    (∀ c : ℕ, c = 4 ∨ c = 6 →
      (¬ IsSquare ((2*((n : ℤ)-c))^2 - 8*c)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
        t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)*2*(t-1)-1 ≠ 0) →
    ∃ c p q : ℕ, (c = 4 ∨ c = 6) ∧ 3 < q ∧ q.Prime ∧ p.Prime ∧
      p+c*q = n ∧ (p*2*(q-1)-1).Prime

lemma between {m d : ℤ} (hd : 0 < d) (hu : d < 2*m-1) :
    ¬ IsSquare (m^2-d) := by
  rintro ⟨z,hz⟩
  have sq : |z|^2 = z*z := by rw [sq_abs, pow_two]
  have := abs_nonneg z
  by_cases h : m ≤ |z|
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |z| + m by omega)]
  · have e : |z| ≤ m-1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ m - 1 + |z| by omega)]

lemma large_not_dvd {ℓ : ℕ} (h : ℓ.Prime) (hl : 3 < ℓ) : ¬ ℓ ∣ 12 := by
  intro d
  rw [show 12 = 2 * 2 * 3 by decide, h.dvd_mul, h.dvd_mul] at d
  have two : ¬ ℓ ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
  have three : ¬ ℓ ∣ 3 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 3) e; omega
  tauto

theorem admissible : H1 := by
  intro n c b hn hc hb hb' h2 h3
  constructor
  · have cp := Nat.pos_of_dvd_of_pos hc (by decide : 0 < 12)
    have cu := Nat.le_of_dvd (by decide : 0 < 12) hc
    apply between
    · positivity
    · have h : (4 : ℤ)*b*c ≤ 4*2*12 := by
        exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb') cu
      have g : (1 : ℤ)*((n : ℤ)-c) ≤ b*((n : ℤ)-c) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
  intro ℓ hℓ
  by_cases e : (n : ZMod ℓ) = c
  · have eq : n % ℓ = c % ℓ := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    rw [e]
    have big := hℓ.two_le
    by_cases small : ℓ ≤ 3
    · interval_cases ℓ
      · contradiction
      · obtain ⟨rfl,rfl⟩ := h3.resolve_left (by exact fun h => h eq)
        exact ⟨2,by decide,by decide,by decide⟩
    let : Fact ℓ.Prime := ⟨hℓ⟩
    have hl : 3 < ℓ := by omega
    have cn : (c : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => large_not_dvd hℓ hl (d.trans hc)
    have nz (k : ℕ) (hk : 0 < k) (hle : k ≤ 3) : (k : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => hl.not_ge (le_trans (Nat.le_of_dvd hk d) hle)
    have two : (2 : ZMod ℓ) ≠ 0 := by simpa using nz 2 (by decide) (by decide)
    have three : (3 : ZMod ℓ) ≠ 0 := by simpa using nz 3 (by decide) (by decide)
    by_cases v : (c : ZMod ℓ)*b = -1
    · refine ⟨3,three,?_,?_⟩
      · rw [show (c : ZMod ℓ)-c*3 = -(2*c) by ring]
        exact neg_ne_zero.mpr (mul_ne_zero two cn)
      · rw [show ((c : ZMod ℓ)-c*3)*b*(3-1)-1 = -4*(c*(b : ZMod ℓ))-1 by ring,
            v, show (-4 : ZMod ℓ)*(-1)-1 = 3 by ring]
        exact three
    · refine ⟨2,two,?_,?_⟩
      · rw [show (c : ZMod ℓ)-c*2 = -c by ring]
        exact neg_ne_zero.mpr cn
      · rw [show ((c : ZMod ℓ)-c*2)*b*(2-1)-1 = -(c*(b : ZMod ℓ)-(-1)) by ring]
        exact neg_ne_zero.mpr (sub_ne_zero.mpr v)
  · let : Fact ℓ.Prime := ⟨hℓ⟩
    refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [mul_one]
      exact sub_ne_zero.mpr e
    · simp

lemma transfer {n c b p q : ℕ} (hc : c ∣ 12) (hb : c.totient = b)
    (hq : 3 < q) (qp : q.Prime) (pp : p.Prime) (sum : p+c*q = n)
    (test : (p*b*(q-1)-1).Prime) : 0 < OeisA233566.a n := by
  have cop : c.Coprime q := (qp.coprime_iff_not_dvd.mpr
    (fun d => large_not_dvd qp hq (d.trans hc))).symm
  have cp := Nat.pos_of_dvd_of_pos hc (by decide : 0 < 12)
  have := Nat.mul_pos cp qp.pos
  refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),pp,?_⟩⟩
  rwa [show n-p = c*q by omega, Nat.totient_mul cop, Nat.totient_prime qp, hb,
    ← mul_assoc]

theorem main : H1 → H2 → H3 → OMA.R_OeisA233566_conjecture_1_R1.H2 := by
  intro loc first last n hn
  by_cases rem : n%6 = 5
  · have hs := last n hn rem (by
      intro c hc
      have hd : c ∣ 12 := by rcases hc with rfl | rfl <;> decide
      have g := loc n c 2 hn hd (by decide) (by decide) (by omega) (by omega)
      norm_num at g ⊢
      exact g)
    obtain ⟨c,p,q,hc,hq,qp,pp,s,r⟩ := hs
    exact transfer (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide) hq qp pp s r
  · have cases : ∃ c : ℕ, (n%2 = 0 ∧ c = 1) ∨ (n%2 = 1 ∧ n%3 ≠ 2 ∧ c = 2) := by
      by_cases h : n%2 = 0
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
    obtain ⟨c,cls⟩ := cases
    have facts : c ∣ 12 ∧ c.totient = 1 := by
      rcases cls with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> decide
    obtain ⟨disc,good⟩ := loc n c 1 hn facts.1 (by decide) (by decide) (by omega) (by omega)
    obtain ⟨p,q,hq,qp,pp,s,r⟩ := first n c hn cls (by simpa using disc)
      (by simpa using good)
    exact transfer facts.1 facts.2 hq qp pp s (by simpa using r)

end OMA.R_OeisA233566_conjecture_1_R1_H2_R2
