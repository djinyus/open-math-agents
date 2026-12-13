import OMAReductions.R_OeisA34693_a_unbounded_R1
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# A034693 and the Jacobsthal function

Credit: @djinyus
Uses: #1863527, #2413367
Source: https://oeis.org/A034693

A string of L consecutive integers each sharing a factor with M forces
a(n) > L for some M < n < 2M. Take the last unit y before the string.
Lifting its modular inverse into (M,2M) ensures that the potential prime
kn+1 is larger than M. It is congruent to n(k+y), so it cannot be prime
for 1 ≤ k ≤ L. The proof works for arbitrary M, including prime powers.

H1 is proved below. H2 is a sufficient growth condition on the Jacobsthal
function, with no reference to primes in progressions. It is open here.
The gap estimates discussed in https://math.dartmouth.edu/~carlp/longgaps.pdf
do not by themselves establish this growth rate.
-/

namespace OMA.R_OeisA34693_a_unbounded_R1_H2_R1

open OeisA34693

/-- A finite transfer, without any asymptotic assumption. -/
def H1 : Prop := ∀ M L y : ℕ, 1 < M → 0 < y →
    (∀ i : ℕ, 0 < i → i ≤ L → ¬ (y+i).Coprime M) →
    ∃ n : ℕ, M < n ∧ n < 2*M ∧ L < a n

/-- Non-coprime runs arbitrarily long relative to log M times log log M. -/
def H2 : Prop := ∀ C : ℕ, ∃ M L y : ℕ, 16 ≤ M ∧ 0 < y ∧
    (∀ i : ℕ, 0 < i → i ≤ L → ¬ (y+i).Coprime M) ∧
    C * ((Nat.log 2 M + 1) * (Nat.log 2 (Nat.log 2 M + 1) + 1)) < L

lemma first_prime {n : ℕ} (hn : 0 < n) : (a n * n + 1).Prime := by
  obtain ⟨p,hp,hgt,hp1⟩ := Nat.exists_prime_gt_modEq_one 1 hn.ne'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hgt.le).mp hp1.symm
  have ex : ∃ t : ℕ, (t*n+1).Prime := by
    refine ⟨k, ?_⟩
    rwa [mul_comm, add_comm, ← hk]
  unfold a
  rw [Nat.nth_zero_of_exists ex]
  exact Nat.find_spec ex

lemma lift_inverse {M y : ℕ} (hM : 1 < M) (hy : y.Coprime M) :
    ∃ n : ℕ, M < n ∧ n < 2*M ∧ n*y ≡ 1 [MOD M] := by
  let : NeZero M := ⟨by omega⟩
  let r := (y : ZMod M)⁻¹
  have hr : r.val * y ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one, mul_comm]
    exact ZMod.coe_mul_inv_eq_one y hy
  have hlt := r.val_lt
  have hpos : r.val ≠ 0 := by
    intro he
    change r.val * y % M = 1 % M at hr
    rw [he, zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt hM] at hr
    contradiction
  refine ⟨r.val + M, by omega, by omega, ?_⟩
  rwa [add_mul, Nat.ModEq, Nat.add_mul_mod_self_left]

theorem transfer : H1 := by
  intro M L y hM hy block
  let z := Nat.findGreatest (fun j => j.Coprime M) y
  have hz : z.Coprime M :=
    Nat.findGreatest_spec (P := fun j => j.Coprime M) hy (Nat.coprime_one_left M)
  have hzy : z ≤ y := Nat.findGreatest_le y
  obtain ⟨n,hn,hu,inv⟩ := lift_inverse hM hz
  refine ⟨n,hn,hu,?_⟩
  have hp := first_prime (n := n) (by omega)
  have ha : 0 < a n := by
    by_contra! h
    rw [show a n = 0 by omega, zero_mul, zero_add] at hp
    exact Nat.not_prime_one hp
  have big : M < a n * n + 1 := by
    have := Nat.mul_le_mul_right n ha
    omega
  have cop : (a n * n + 1).Coprime M :=
    hp.coprime_iff_not_dvd.mpr (fun d => big.not_ge (Nat.le_of_dvd (by omega) d))
  have eq : n * (z + a n) ≡ a n * n + 1 [MOD M] := by
    rw [mul_add, add_comm, mul_comm n (a n)]
    exact inv.add_left _
  have full : (n * (z + a n)).Coprime M := eq.gcd_eq.trans cop
  have unit : (z + a n).Coprime M :=
    Nat.coprime_of_dvd fun p pp d => pp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right d n) full)
  have hgt : y < z + a n := by
    by_contra! h
    have : z + a n ≤ z := Nat.le_findGreatest (P := fun j => j.Coprime M) h unit
    omega
  by_contra! h
  apply block (z + a n - y) (by omega) (by omega)
  rwa [Nat.add_sub_of_le hgt.le]

lemma log_step {m n : ℕ} (hm : 0 < m) (h : n ≤ 2*m) :
    Nat.log 2 n + 1 ≤ 2 * (Nat.log 2 m + 1) := by
  rw [mul_comm] at h
  have e := Nat.log_mono_right (b := 2) h
  rw [Nat.log_mul_base (by decide) hm.ne'] at e
  omega

theorem main : H1 → H2 → OMA.R_OeisA34693_a_unbounded_R1.H2 := by
  intro move gaps C
  obtain ⟨M,L,y,hM,hy,block,bound⟩ := gaps (4*C)
  obtain ⟨n,hn,hu,hL⟩ := move M L y (by omega) hy block
  have h := log_step (by omega) hu.le
  have h' := log_step (by omega) h
  refine ⟨n,by omega,lt_of_le_of_lt ?_ (bound.trans hL)⟩
  apply le_trans (Nat.mul_le_mul_left C (Nat.mul_le_mul h h'))
  exact le_of_eq (by ring)

end OMA.R_OeisA34693_a_unbounded_R1_H2_R1
