import OMAReductions.R_oeis_a005434_R1
import Mathlib

/-!
# An integer recurrence for the even comparison in A005434

In a spectrum of length n with least positive period p (default n), remove
the initial zero and subtract p. The result is a spectrum s of length b=n-p.
For b < p every s is possible. For b ≥ p it suffices to check p is a period
of the shorter word, allowing p=b, and to exclude complementary shifts
q and p-q in s for 0 < q < p. This tests primitivity by membership alone.

The two bounds use the intermediate scale 5 a(⌊k/2⌋) / 2. They are
hypotheses, not estimates assumed to have been established elsewhere.
-/

namespace OMA.R_oeis_a005434_R1_H2_R2

open OMA.S_oeis_a005434 (a autocorrelation)

/-- Six-step growth at the half-length scale. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k →
  5 * (a (k/2) : ℤ) < 2 * ((a (k+6) : ℤ) - a k)

/-- A bound for the oscillation of the short-period counts in a recursion
on finite sets of natural numbers. The recursion never enumerates words. -/
def H2 : Prop :=
  ∀ F : ℕ → Finset (Finset ℕ), F 0 = {∅} →
  (∀ n : ℕ, 0 < n →
    F n = (Finset.Icc 1 n).biUnion fun p =>
      let b := n-p
      ((F b).filter fun s => b < p ∨
        ((p = b ∨ p ∈ s) ∧ ∀ q ∈ s, 0 < q → q < p → p-q ∉ s)).image
          (fun s => insert 0 (s.image fun j => j+p))) →
  let basic (n : ℕ) (s : Finset ℕ) := (insert n (s.erase 0)).min' (by simp)
  let c (start n : ℕ) := ((F n).filter fun s =>
    2 * basic n s ≤ n ∧ (start < 24 ∨ 12 ∉ s)).card
  let d (start n : ℕ) := (c start (n+1) : ℤ) - c start n
  ∀ k : ℕ, 1 ≤ k → 2 * (d (2*k) (2*k) - d (2*k) (2*k+12)) ≤ 5 * (F (k/2)).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a005434.R1.lean (via LTS Wiki)
-- Reuse the window, padding and cutting arguments of R1 below.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem spectra_recursion :
    let F (n : ℕ) := Finset.univ.image (@autocorrelation n)
    ∀ n : ℕ, 0 < n →
    F n = (Finset.Icc 1 n).biUnion fun p =>
      let b := n-p
      ((F b).filter fun s => b < p ∨
        ((p = b ∨ p ∈ s) ∧ ∀ q ∈ s, 0 < q → q < p → p-q ∉ s)).image
          (fun s => insert 0 (s.image fun j => j+p)) := by
  let window (w : ℕ → Bool) (n q : ℕ) : Prop :=
    ∀ j : ℕ, j + q < n → w j = w (j+q)

  have mem_autocorrelation (w : ℕ → Bool) (n q : ℕ) :
      q ∈ OMA.S_oeis_a005434.autocorrelation (fun j : Fin n => w j) ↔
        q < n ∧ window w n q := by
    simp only [OMA.S_oeis_a005434.autocorrelation, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hq,h⟩
      refine ⟨hq,fun j hj => ?_⟩
      exact h ⟨j,by omega⟩ hj
    · rintro ⟨hq,h⟩
      exact ⟨hq,fun j hj => h j.val hj⟩

  have periodic_mod {w : ℕ → Bool} {p : ℕ} (hp : ∀ j, w (j+p) = w j)
      (j : ℕ) : w j = w (j % p) := by
    by_cases h : p=0
    · simp [h]
    · induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases hj : j < p
        · rw [Nat.mod_eq_of_lt hj]
        · have e : j-p+p=j := by omega
          calc w j = w ((j-p)+p) := by rw [e]
               _ = w (j-p) := hp _
               _ = w ((j-p)%p) := ih _ (by omega)
               _ = w (j%p) := by nth_rw 2 [← e]; rw [Nat.add_mod_right]

  have window_long {w : ℕ → Bool} {p n q : ℕ} (hp : 0<p) (per : ∀ j, w (j+p)=w j)
      (fits : q+p≤n) :
      window w n q ↔ ∀ j : ℕ, j<p → w j = w (j+q) := by
    constructor
    · intro h j hj
      exact h j (by omega)
    · intro h j _
      calc w j = w (j%p) := periodic_mod per _
           _ = w (j%p+q) := h _ (Nat.mod_lt _ hp)
           _ = w ((j%p+q)%p) := periodic_mod per _
           _ = w ((j+q)%p) := by rw [Nat.mod_add_mod]
           _ = w (j+q) := (periodic_mod per _).symm

  have window_shift {w : ℕ → Bool} {d : ℕ} (per : ∀ j, w (j+d)=w j)
      (n q : ℕ) : window w (n+d) (q+d) ↔ window w n q := by
    unfold window
    simp only [← Nat.add_assoc, Nat.add_lt_add_iff_right, per]

  let sig (w : ℕ → Bool) (n : ℕ) :=
    OMA.S_oeis_a005434.autocorrelation (fun j : Fin n => w j)

  let moment (w : ℕ → Bool) (z : ℂ) (p : ℕ) :=
    ∑ j ∈ Finset.range p, if w j then z ^ j else 0

  have cycle_sum (f : ℕ → ℂ) (p : ℕ) (per : ∀ i, f (i+p)=f i) (q : ℕ) :
      (∑ j ∈ Finset.range p, f (q+j)) = ∑ j ∈ Finset.range p, f j := by
    induction q with
    | zero => simp
    | succ q ih =>
      have h := Finset.sum_range_succ' (fun j => f (q+j)) p
      have g := Finset.sum_range_succ (fun j => f (q+j)) p
      simp only [Nat.add_zero,← Nat.add_assoc] at h g
      simp only [Nat.succ_add, Nat.add_succ] at *
      rw [per] at g
      rw [g] at h
      rw [← ih]
      linear_combination -h

  have moment_vanish {w : ℕ → Bool} {z : ℂ} {p q : ℕ}
      (hz : IsPrimitiveRoot z p) (hq : 0<q) (hpq : q<p)
      (per : ∀ j, w (j+p)=w j) (shift : ∀ j, j<p → w j = w (j+q)) :
      moment w z p = 0 := by
    let f : ℕ → ℂ := fun j => if w j then z^j else 0
    have hf (j : ℕ) : f (j+p)=f j := by
      simp [f,per,pow_add,hz.pow_eq_one]
    have hs (j : ℕ) (hj : j<p) : f (q+j)=z^q*f j := by
      simp only [f,add_comm q j,← shift j hj,pow_add]
      split <;> ring
    have h := cycle_sum f p hf q
    have e : z^q*moment w z p = 1*moment w z p := by
      simp only [moment, Finset.mul_sum, one_mul]
      simpa only [f] using (Finset.sum_congr rfl
        (fun i hi => (hs i (Finset.mem_range.mp hi)).symm)).trans h
    by_contra hm
    exact hz.pow_ne_one_of_pos_of_lt (by omega) hpq (mul_right_cancel₀ hm e)

  let pad (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) : Bool :=
    if j%p < b then u (j%p) else c

  have pad_period (b p : ℕ) (u : ℕ → Bool) (c : Bool) (j : ℕ) :
      pad b p u c (j+p) = pad b p u c j := by simp [pad]

  have pad_head {b p : ℕ} (hbp : b≤p) (u : ℕ → Bool) (c : Bool) {j : ℕ} (hj : j<b) :
      pad b p u c j = u j := by simp [pad, Nat.mod_eq_of_lt (by omega : j<p),hj]

  have pad_middle {b p : ℕ} (u : ℕ → Bool) (c : Bool) {j : ℕ} (hb : b≤j) (hp : j<p) :
      pad b p u c j = c := by simp [pad, Nat.mod_eq_of_lt hp, Nat.not_lt_of_ge hb]

  have pad_nonzero {b k : ℕ} (hb : 0<b) (hk : 0<k) (u : ℕ → Bool)
      {z : ℂ} (hz : IsPrimitiveRoot z (b+k)) :
      ∃ c, moment (pad b (b+k) u c) z (b+k) ≠ 0 := by
    by_contra! both
    have mid (i : ℕ) (hi : i<k) (c : Bool) : pad b (b+k) u c (b+i) = c :=
      pad_middle _ _ (by omega) (by omega)
    have front (c : Bool) : (∑ j ∈ Finset.range b, if pad b (b+k) u c j then z^j else 0) =
        ∑ j ∈ Finset.range b, if u j then z^j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pad_head (by omega) _ _ (Finset.mem_range.mp hj)]
    have formula (c : Bool) : moment (pad b (b+k) u c) z (b+k) =
        (∑ j ∈ Finset.range b, if u j then z^j else 0) +
          ∑ i ∈ Finset.range k, if c then z^(b+i) else 0 := by
      simp only [moment, Finset.sum_range_add, front]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [mid j (Finset.mem_range.mp hj)]
    have hF := both false
    have hT := both true
    rw [formula] at hF hT
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,add_zero] at hF
    simp only [↓reduceIte,hF,zero_add,pow_add,← Finset.mul_sum] at hT
    have nz : z ≠ 0 := (hz.isUnit (by omega)).ne_zero
    have zer := (mul_eq_zero.mp hT).resolve_left (pow_ne_zero b nz)
    have e := geom_sum_mul z k
    rw [zer,zero_mul] at e
    exact hz.pow_ne_one_of_pos_of_lt (l:=k) (by omega) (by omega) (by linear_combination -e)

  have no_short_period {b k : ℕ} (_hb : 0<b) (_hk : 0<k) (u : ℕ → Bool)
      {z : ℂ} (hz : IsPrimitiveRoot z (b+k)) {c : Bool}
      (hm : moment (pad b (b+k) u c) z (b+k) ≠ 0) {q : ℕ} (hq : 0<q) (hpq : q<b+k) :
      ¬ window (pad b (b+k) u c) (b+k+b) q := by
    intro win
    by_cases small : q≤b
    · exact hm (moment_vanish hz hq hpq (pad_period _ _ _ _)
        ((window_long (by omega) (pad_period _ _ _ _) (by omega)).mp win))
    · have constant (j : ℕ) (hj : j<b) : pad b (b+k) u c j = c := by
        induction j using Nat.strong_induction_on with
        | h j ih =>
          have hw := win j (by omega : j+q < b+k+b)
          rw [hw]
          by_cases early : j+q < b+k
          · exact pad_middle _ _ (by omega) early
          · let t := j+q-(b+k)
            have e : j+q=t+(b+k) := by dsimp [t]; omega
            rw [e,pad_period]
            exact ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
      have allc (j : ℕ) : pad b (b+k) u c j = c := by
        rw [periodic_mod (pad_period _ _ _ _) j]
        have hi := Nat.mod_lt j (by omega : 0<b+k)
        by_cases sm : j%(b+k)<b
        · exact constant _ sm
        · exact pad_middle _ _ (by omega) hi
      exact hm (moment_vanish hz (q:=1) (by decide) (by omega) (pad_period _ _ _ _)
        (fun j _ => (allc j).trans (allc (j+1)).symm))

  have extension {b k : ℕ} (hb : 0<b) (hk : 0<k) (u : ℕ → Bool) :
      ∃ w : ℕ → Bool, sig w (b+k+b) =
        insert 0 ((sig u b).image (fun j => j+(b+k))) := by
    have hz := Complex.isPrimitiveRoot_exp (b+k) (by omega)
    obtain ⟨c,hc⟩ := pad_nonzero hb hk u hz
    let w := pad b (b+k) u c
    have hsig : sig w b = sig u b := by
      have e : (fun j : Fin b => w j) = (fun j : Fin b => u j) := by
        funext j
        exact pad_head (by omega) u c j.isLt
      exact congrArg OMA.S_oeis_a005434.autocorrelation e
    refine ⟨w,?_⟩
    ext q
    simp only [Finset.mem_insert,Finset.mem_image]
    by_cases h₀ : q = 0
    · subst q
      simp [sig,mem_autocorrelation,window,show 0<b+k+b by omega]
    · by_cases hsmall : q<b+k
      · have hnot : q ∉ sig w (b+k+b) := by
          intro hm
          exact no_short_period hb hk u hz hc (by omega) hsmall ((mem_autocorrelation ..).mp hm).2
        constructor
        · exact fun h => False.elim (hnot h)
        · rintro (h | ⟨j,_,hj⟩) <;> omega
      · let r := q-(b+k)
        have e : q=r+(b+k) := by dsimp [r]; omega
        have eqv : q ∈ sig w (b+k+b) ↔ r ∈ sig w b := by
          rw [e,show b+k+b=b+(b+k) by omega]
          simp only [sig,mem_autocorrelation,Nat.add_lt_add_iff_right]
          rw [window_shift (w:=w) (d:=b+k) (pad_period b (b+k) u c)]
        rw [eqv,hsig]
        constructor
        · exact fun hr => Or.inr ⟨r,hr,e.symm⟩
        · rintro (h | ⟨j,hj,hj'⟩)
          · omega
          · rwa [show r=j by omega]

  let signatures (n : ℕ) := Finset.univ.image (@autocorrelation n)
  let basic (n : ℕ) (s : Finset ℕ) : ℕ :=
    (insert n (s.erase 0)).min' (by simp)

  have basic_le_length (n : ℕ) (s : Finset ℕ) : basic n s ≤ n := by
    apply Finset.min'_le
    simp

  have basic_le {n q : ℕ} {s : Finset ℕ} (hq : q≠0) (hs : q∈s) : basic n s ≤ q := by
    apply Finset.min'_le
    simp [hq,hs]

  have basic_mem {n : ℕ} {s : Finset ℕ} (hs : basic n s < n) : basic n s ∈ s := by
    have h := Finset.min'_mem (insert n (s.erase 0)) (by simp)
    change basic n s ∈ insert n (s.erase 0) at h
    simp only [Finset.mem_insert,Finset.mem_erase] at h
    exact (h.resolve_left (ne_of_lt hs)).2

  have sig_exists (n : ℕ) (s : Finset ℕ) : s ∈ signatures n ↔ ∃ w : ℕ → Bool, sig w n = s := by
    classical
    constructor
    · intro hm
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
      let w (i : ℕ) := if h : i<n then u ⟨i,h⟩ else false
      exact ⟨w,congrArg OMA.S_oeis_a005434.autocorrelation (funext fun j => dif_pos j.isLt)⟩
    · rintro ⟨w,rfl⟩
      exact Finset.mem_image.mpr ⟨fun i => w i,Finset.mem_univ _,rfl⟩

  let lifted (p : ℕ) (s : Finset ℕ) := insert 0 (s.image (fun q => q+p))

  have cut_spectrum {p b : ℕ} (hp : 0<p) (hb : 0<b) (w : ℕ → Bool)
      (base : basic (p+b) (sig w (p+b)) = p) :
      sig w (p+b) = lifted p (sig w b) := by
    have pp := basic_mem (by omega : basic (p+b) (sig w (p+b)) < p+b)
    rw [base] at pp
    have win := ((mem_autocorrelation ..).mp pp).2
    ext q
    simp only [lifted,Finset.mem_insert,Finset.mem_image]
    by_cases hz : q=0
    · subst q
      simp [sig,mem_autocorrelation,window,show 0<p+b by omega]
    · constructor
      · intro h
        have lt := ((mem_autocorrelation ..).mp h).1
        have lb := basic_le (n:=p+b) hz h
        let r := q-p
        have eqn : r+p=q := by dsimp [r]; omega
        refine Or.inr ⟨r,(mem_autocorrelation ..).mpr ⟨by omega,?_⟩,eqn⟩
        intro j hj
        have he := ((mem_autocorrelation ..).mp h).2 j (by omega)
        exact he.trans (by simpa [← Nat.add_assoc,eqn,Nat.add_assoc] using (win (j+r) (by omega)).symm)
      · rintro (h | ⟨r,hr,rfl⟩)
        · contradiction
        · obtain ⟨hlt,hw⟩ := (mem_autocorrelation ..).mp hr
          apply (mem_autocorrelation ..).mpr
          refine ⟨by omega,fun j hj => ?_⟩
          exact (hw j (by omega)).trans (by simpa [Nat.add_assoc] using win (j+r) (by omega))

  /- A nonempty unbordered word models the length-zero member of the border classes. -/
  have unbordered (n : ℕ) (hn : 0<n) : sig (fun j => decide (j=0)) n = {0} := by
    ext q
    rw [show (q ∈ sig (fun j => decide (j=0)) n) ↔ _ from mem_autocorrelation (fun j => decide (j=0)) n q,Finset.mem_singleton]
    constructor
    · rintro ⟨hq,hw⟩
      have eq := hw 0 (by simpa using hq)
      simpa using eq.symm
    · rintro rfl
      exact ⟨hn,fun j _ => by simp⟩

  have zero_mem_sig {n : ℕ} (hn : 0<n) (w : ℕ→Bool) : 0 ∈ sig w n :=
    (mem_autocorrelation ..).mpr ⟨hn,fun _ _ => by simp⟩


  -- With a complete block available, complementary periods on the shorter
  -- word are exactly what makes a shift wrap around the end of the block.
  have wrap {b p q : ℕ} (hpb : p ≤ b) (hq : 0 < q) (hqp : q < p)
      {w : ℕ → Bool} (per : window w (p+b) p) :
      q ∈ sig w (p+b) ↔ q ∈ sig w b ∧ p-q ∈ sig w b := by
    constructor
    · intro hm
      have h := ((mem_autocorrelation ..).mp hm).2
      refine ⟨(mem_autocorrelation ..).mpr ⟨by omega, fun j hj => h j (by omega)⟩,
        (mem_autocorrelation ..).mpr ⟨by omega, ?_⟩⟩
      intro j hj
      have a1 := h (j+(p-q)) (by omega)
      rw [show j+(p-q)+q = j+p by omega] at a1
      exact (per j (by omega)).trans a1.symm
    · rintro ⟨h1,h2⟩
      have f := ((mem_autocorrelation ..).mp h1).2
      have g := ((mem_autocorrelation ..).mp h2).2
      apply (mem_autocorrelation ..).mpr
      refine ⟨by omega,?_⟩
      intro j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases big : p ≤ j
        · have e := ih (j-p) (by omega) (by omega)
          have a1 := per (j-p) (by omega)
          have a2 := per (j-p+q) (by omega)
          rw [show j-p+p=j by omega] at a1
          rw [show j-p+q+p=j+q by omega] at a2
          exact a1.symm.trans (e.trans a2)
        by_cases fit : j+q < b
        · exact f j fit
        have a1 := g (j+q-p) (by omega)
        have a2 := per (j+q-p) (by omega)
        rw [show j+q-p+(p-q)=j by omega] at a1
        rw [show j+q-p+p=j+q by omega] at a2
        exact a1.symm.trans a2

  have realize {p b : ℕ} (hp : 0 < p) (u : ℕ → Bool)
      (test : b < p ∨ ((p = b ∨ p ∈ sig u b) ∧
        ∀ q ∈ sig u b, 0 < q → q < p → p-q ∉ sig u b)) :
      lifted p (sig u b) ∈ signatures (p+b) := by
    apply (sig_exists ..).mpr
    rcases test with gap|⟨per,primitive⟩
    · by_cases bz : b = 0
      · subst b
        have he : sig u 0 = ∅ := by ext j; simp [sig,mem_autocorrelation]
        rw [he]
        simpa [lifted] using
          (show ∃ w, sig w p = {0} from ⟨fun j => decide (j=0), unbordered p hp⟩)
      let k := p-b
      have hk : 0 < k := by unfold k; omega
      obtain ⟨v,hv⟩ := extension (by omega : 0 < b) hk u
      change sig v (b+k+b) = lifted (b+k) (sig u b) at hv
      rw [show b+k = p by unfold k; omega] at hv
      exact ⟨v,hv⟩
    · have hpb : p ≤ b := by
        rcases per with h|h
        · exact h.le
        · exact ((mem_autocorrelation ..).mp h).1.le
      let w := fun j : ℕ => if j < b then u j else u (j-p)
      have hw : sig w b = sig u b := by
        apply congrArg (@autocorrelation b)
        funext j
        exact if_pos j.isLt
      have W : window w (p+b) p := by
        intro j hj
        have small : j < b := by omega
        simp only [w, if_pos small]
        split
        · rcases per with h|h
          · omega
          · exact ((mem_autocorrelation ..).mp h).2 j (by omega)
        · simp
      have base : basic (p+b) (sig w (p+b)) = p := by
        have pwin : p ∈ sig w (p+b) := (mem_autocorrelation ..).mpr ⟨by omega,W⟩
        apply le_antisymm (basic_le (by omega) pwin)
        by_contra! h
        let q := basic (p+b) (sig w (p+b))
        have hqp : q < p := h
        have hq : 0 < q := by
          have hm := Finset.min'_mem (insert (p+b) ((sig w (p+b)).erase 0)) (by simp)
          change q ∈ insert (p+b) ((sig w (p+b)).erase 0) at hm
          simp only [Finset.mem_insert, Finset.mem_erase] at hm
          omega
        have hm : q ∈ sig w (p+b) := basic_mem (by change q < p+b; omega)
        have pair := (wrap hpb hq hqp W).mp hm
        rw [hw] at pair
        exact primitive q pair.1 hq hqp pair.2
      exact ⟨w, (cut_spectrum hp (by omega) w base).trans (congrArg (lifted p) hw)⟩

  intro F n hn
  ext s
  rw [Finset.mem_biUnion]
  constructor
  · intro hs
    obtain ⟨w,rfl⟩ := (sig_exists ..).mp hs
    let p := basic n (sig w n)
    have hpn : p ≤ n := basic_le_length _ _
    have hp : 0 < p := by
      have hm := Finset.min'_mem (insert n ((sig w n).erase 0)) (by simp)
      change p ∈ insert n ((sig w n).erase 0) at hm
      simp only [Finset.mem_insert, Finset.mem_erase] at hm
      omega
    refine ⟨p, Finset.mem_Icc.mpr ⟨hp,hpn⟩, Finset.mem_image.mpr
      ⟨sig w (n-p), Finset.mem_filter.mpr ⟨(sig_exists ..).mpr ⟨w,rfl⟩,?_⟩,?_⟩⟩
    · by_cases gap : n-p < p
      · exact Or.inl gap
      have hm : p ∈ sig w n := basic_mem (by change p < n; omega)
      have W := ((mem_autocorrelation ..).mp hm).2
      refine Or.inr ⟨?_,?_⟩
      · by_cases he : p = n-p
        · exact Or.inl he
        exact Or.inr ((mem_autocorrelation ..).mpr
          ⟨by omega, fun j hj => W j (by omega)⟩)
      · intro q hq h0 hqp hcomp
        have per : window w (p+(n-p)) p := by rwa [Nat.add_sub_of_le hpn]
        have hbad := (wrap (by omega : p ≤ n-p) h0 hqp per).mpr ⟨hq,hcomp⟩
        rw [Nat.add_sub_of_le hpn] at hbad
        have hle : p ≤ q := basic_le (by omega) hbad
        omega
    · change lifted p (sig w (n-p)) = sig w n
      by_cases eq : n-p = 0
      · rw [eq,show sig w 0 = ∅ by ext j; simp [sig,mem_autocorrelation]]
        simp only [lifted,Finset.image_empty,Finset.insert_empty]
        ext q
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact zero_mem_sig hn w
        · intro hq
          by_contra hne
          have hle : p ≤ q := basic_le hne hq
          have := ((mem_autocorrelation ..).mp hq).1
          omega
      have base : basic (p+(n-p)) (sig w (p+(n-p))) = p := by
        rw [Nat.add_sub_of_le hpn]
      have h := cut_spectrum hp (by omega : 0 < n-p) w base
      rw [Nat.add_sub_of_le hpn] at h
      exact h.symm
  · rintro ⟨p,hp,hm⟩
    obtain ⟨hp0,hpn⟩ := Finset.mem_Icc.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hs,test⟩ := Finset.mem_filter.mp ht
    obtain ⟨u,rfl⟩ := (sig_exists ..).mp hs
    have result := realize (b:=n-p) hp0 u test
    rw [Nat.add_sub_of_le hpn] at result
    exact result

theorem main : H1 → H2 → OMA.R_oeis_a005434_R1.H2 := by
  intro growth oscillation
  let F (n : ℕ) := Finset.univ.image (@autocorrelation n)
  have empty : F 0 = {∅} := by
    have h (u : Fin 0 → Bool) : autocorrelation u = ∅ := by simp [autocorrelation]
    ext s
    simp [F, h]
  have estimate := oscillation F empty spectra_recursion
  unfold OMA.R_oeis_a005434_R1.H2
  intro signatures basic shortCount shortDelta k hk
  have high := growth k hk
  have low := estimate k hk
  change 2 * (shortDelta (2*k) (2*k) - shortDelta (2*k) (2*k+12)) ≤
    5 * (a (k/2) : ℤ) at low
  omega

end OMA.R_oeis_a005434_R1_H2_R2
