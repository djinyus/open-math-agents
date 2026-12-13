import OMAReductions.R_OeisA233566_conjecture_2_R1
import Mathlib.Algebra.Field.ZMod

/-!
# A233566, reducing the square variant to prime values of cubics

Credit: @djinyus
Source: https://oeis.org/A233566

Take n = p + cq with q a prime above 3. For c = 1,2,3,4,6 the totient
of cq is b(q-1), with b respectively 1,1,2,2,2. Thus only two linear
forms and one cubic need to be prime together.

The local condition is proved below. Choose c distinct from n modulo 2
and 3. At a prime where n and c differ, use t = 1. Otherwise the prime
is at least 5, and c is nonzero. At t = 2 the cubic is c²b - 1.
If that vanishes, at t = -1 it is -9, which is nonzero.

The two global hypotheses on simultaneous primality remain open. The
class 5 modulo 6 gets two options because c = 4 alone fails at 12125.
There c = 6 gives q = 331, p = 10139 and the prime 67847551859.
-/

namespace OMA.R_OeisA233566_conjecture_2_R1_H2_R2

/-- No local obstruction for these two linear forms and the cubic. -/
def H1 : Prop := ∀ n c b : ℕ, c ∣ 12 → n%2 ≠ c%2 → n%3 ≠ c%3 →
  ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
    t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)^2*b*(t-1)-1 ≠ 0

/-- One choice of coefficient suffices in five residue classes if these
locally admissible forms attain prime values together. -/
def H2 : Prop := ∀ n c b : ℕ, 10000 < n →
  ((n%2 = 0 ∧ n%3 ≠ 1 ∧ c = 1 ∧ b = 1) ∨
   (n%2 = 1 ∧ n%3 ≠ 2 ∧ c = 2 ∧ b = 1) ∨
   (n%6 = 4 ∧ c = 3 ∧ b = 2)) →
  (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
    t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)^2*b*(t-1)-1 ≠ 0) →
  ∃ p q : ℕ, 3 < q ∧ q.Prime ∧ p.Prime ∧ p+c*q = n ∧
    (p^2*b*(q-1)-1).Prime

/-- The remaining residue class allows either of two admissible systems. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n → n%6 = 5 →
  (∀ c : ℕ, c = 4 ∨ c = 6 → ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ZMod ℓ,
    t ≠ 0 ∧ n-c*t ≠ 0 ∧ (n-c*t)^2*2*(t-1)-1 ≠ 0) →
  ∃ c p q : ℕ, (c = 4 ∨ c = 6) ∧ 3 < q ∧ q.Prime ∧ p.Prime ∧
    p+c*q = n ∧ (p^2*2*(q-1)-1).Prime

lemma large_not_dvd {ℓ : ℕ} (h : ℓ.Prime) (hl : 3 < ℓ) : ¬ ℓ ∣ 12 := by
  intro d
  rw [show 12 = 2 * 2 * 3 by decide, h.dvd_mul, h.dvd_mul] at d
  have two : ¬ ℓ ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
  have three : ¬ ℓ ∣ 3 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 3) e; omega
  tauto

theorem admissible : H1 := by
  intro n c b hc h2 h3 ℓ hℓ
  let : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases e : (n : ZMod ℓ) = c
  · have eq : n % ℓ = c % ℓ := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    have hl : 3 < ℓ := by
      have := hℓ.two_le
      by_contra! h
      interval_cases ℓ <;> contradiction
    have cn : (c : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => large_not_dvd hℓ hl (d.trans hc)
    have nz (k : ℕ) (hk : 0 < k) (hle : k ≤ 3) : (k : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => hl.not_ge (le_trans (Nat.le_of_dvd hk d) hle)
    have two : (2 : ZMod ℓ) ≠ 0 := by simpa using nz 2 (by decide) (by decide)
    have three : (3 : ZMod ℓ) ≠ 0 := by simpa using nz 3 (by decide) (by decide)
    rw [e]
    by_cases v : (c : ZMod ℓ)^2*b = 1
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
      · rw [show (c : ZMod ℓ)-c*(-1) = 2*c by ring]
        exact mul_ne_zero two cn
      · rw [show ((c : ZMod ℓ)-c*(-1))^2*b*(-1-1)-1 = -8*(c^2*(b : ZMod ℓ))-1 by ring,
            v, show (-8 : ZMod ℓ)*1-1 = -(3^2) by ring]
        exact neg_ne_zero.mpr (pow_ne_zero _ three)
    · refine ⟨2,two,?_,?_⟩
      · rw [show (c : ZMod ℓ)-c*2 = -c by ring]
        exact neg_ne_zero.mpr cn
      · rw [show ((c : ZMod ℓ)-c*2)^2*b*(2-1)-1 = c^2*(b : ZMod ℓ)-1 by ring]
        exact sub_ne_zero.mpr v
  · refine ⟨1,one_ne_zero,?_,?_⟩
    · rw [mul_one]
      exact sub_ne_zero.mpr e
    · simp

lemma transfer {n c b p q : ℕ} (hc : c ∣ 12) (hb : c.totient = b)
    (hq : 3 < q) (qp : q.Prime) (pp : p.Prime) (sum : p+c*q = n)
    (test : (p^2*b*(q-1)-1).Prime) :
    ∃ r < n, r.Prime ∧ (r^2*(n-r).totient-1).Prime := by
  have cop : c.Coprime q := (qp.coprime_iff_not_dvd.mpr
    (fun d => large_not_dvd qp hq (d.trans hc))).symm
  have cp := Nat.pos_of_dvd_of_pos hc (by decide : 0 < 12)
  have := Nat.mul_pos cp qp.pos
  refine ⟨p,by omega,pp,?_⟩
  rwa [show n-p = c*q by omega, Nat.totient_mul cop, Nat.totient_prime qp, hb,
    ← mul_assoc]

theorem main : H1 → H2 → H3 → OMA.R_OeisA233566_conjecture_2_R1.H2 := by
  intro loc first last n hn
  by_cases rem : n%6 = 5
  · have hs := last n hn rem (by
      intro c hc
      apply loc n c 2
      · rcases hc with rfl | rfl <;> decide
      · omega
      · omega)
    obtain ⟨c,p,q,hc,hq,qp,pp,s,r⟩ := hs
    exact transfer (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide) hq qp pp s r
  · have cases : ∃ c b : ℕ,
        (n%2 = 0 ∧ n%3 ≠ 1 ∧ c = 1 ∧ b = 1) ∨
        (n%2 = 1 ∧ n%3 ≠ 2 ∧ c = 2 ∧ b = 1) ∨
        (n%6 = 4 ∧ c = 3 ∧ b = 2) := by
      by_cases h : n%2 = 1
      · exact ⟨2,1,by omega⟩
      by_cases k : n%3 = 1
      · exact ⟨3,2,by omega⟩
      · exact ⟨1,1,by omega⟩
    obtain ⟨c,b,cls⟩ := cases
    have facts : c ∣ 12 ∧ c.totient = b := by
      rcases cls with ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide
    obtain ⟨p,q,hq,qp,pp,s,r⟩ := first n c b hn cls
      (loc n c b facts.1 (by omega) (by omega))
    exact transfer facts.1 facts.2 hq qp pp s r

end OMA.R_OeisA233566_conjecture_2_R1_H2_R2
