import OMAReductions.R_oeis_a250844_R1

/-!
# A250844, excluding all positive differences below 32

Source: https://oeis.org/A250844
Credit: @djinyus

PR #222237 identified 6, 32 and 38 as the possible gaps below 42.
We additionally eliminate 6 and restrict each remaining Diophantine
equation. Both bases are even, so their seventh powers vanish modulo
128. Modulo 49, the residue of a seventh power depends only on the
base modulo 7. A gap of 6 forces the upper exponent to be one, making
the smaller prime equal to z^7+1, a contradiction. A residual case of
10 is impossible modulo 43.

The pairwise bound does not require infinitely many terms. Infinitude
is a separate input because the natural-number enumeration returns
zero after the last term of a finite sequence.
-/

namespace OMA.R_oeis_a250844_R1_H1_R2
open OMA.S_oeis_a250844

def H1 : Prop := Set.Infinite {p : ℕ | IsTerm p}

/-- Gap 32 forces two higher exponents and two possible base pairs modulo 7. -/
def H2 : Prop := ∀ x y u z : ℕ, 2 ≤ x → 2 ≤ u → 0 < y → 0 < z → 2 ∣ y → 2 ∣ z →
  ((y%7 = 4 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 3)) →
  ((x%2 = 1 ∧ u%16 = (x+4)%16) ∨ (x%2 = 0 ∧ u%16 = (x+12)%16)) →
  (7^x+y^7).Prime → (7^u+z^7).Prime → 7^u+z^7 ≠ 7^x+y^7+32

/-- Gap 38 fixes the sum of the exponents modulo 16. -/
def H3 : Prop := ∀ x y u z : ℕ, 2 ≤ x → 0 < u → 0 < y → 0 < z → 2 ∣ y → 2 ∣ z →
  ((u = 1 ∧ ((y%7 = 5 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 2))) ∨
    (2 ≤ u ∧ y%7 = 2 ∧ z%7 = 5)) →
  x%2 = 0 → (x+u)%16 = 5 →
  (7^x+y^7).Prime → (7^u+z^7).Prime → 7^u+z^7 ≠ 7^x+y^7+38

lemma period (m k u : ℕ) (hk : 7^k ≡ 1 [MOD m]) :
    7^u % m = 7^(u%k) % m := by
  have h := (hk.pow (u/k)).mul_left (7^(u%k))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
  exact h

lemma even7 {x : ℕ} (h : 2 ∣ x) : x^7 % 128 = 0 := by
  obtain ⟨v,rfl⟩ := h
  rw [mul_pow]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right (2^7) _)

lemma mod49 (y : ℕ) : y^7 % 49 = (y%7)^7 % 49 := by
  have ht : ∀ i : Fin 49, i.val^7 % 49 = (i.val%7)^7 % 49 := by decide +kernel
  have h := ht ⟨y%49,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [Nat.mod_mod_of_dvd y (by decide : 7 ∣ 49)] at h
  rw [Nat.pow_mod y 7 49]
  exact h


lemma mod43 (y : ℕ) : y^7 % 43 ∈ [0,1,6,7,36,37,42] := by
  have ht : ∀ i : Fin 43, i.val^7 % 43 ∈ [0,1,6,7,36,37,42] := by decide +kernel
  rw [Nat.pow_mod y 7 43]
  exact ht ⟨y%43,Nat.mod_lt _ (by decide)⟩

lemma no17 {y z u : ℕ} (hu : 2 ∣ u) (h : 7^u+z^7 = y^7+17) : False := by
  have ht : 7^u % 43 ∈ [1,6,36] := by
    rw [period 43 6 u (by decide)]
    have cases : u%6 = 0 ∨ u%6 = 2 ∨ u%6 = 4 := by omega
    rcases cases with h0|h0|h0 <;> rw [h0] <;> decide
  have tab : ∀ i ∈ [1,6,36], ∀ j ∈ [0,1,6,7,36,37,42],
      ∀ k ∈ [0,1,6,7,36,37,42], (i+j)%43 ≠ (k+17)%43 := by decide +kernel
  have he := tab _ ht _ (mod43 z) _ (mod43 y)
  omega

lemma base_even {u z : ℕ} (hu : 0 < u) (hp : (7^u+z^7).Prime) : 2 ∣ z := by
  by_contra h
  have oz : Odd z := Nat.not_even_iff_odd.mp (fun he => h he.two_dvd)
  have eo : Even (7^u+z^7) := (show Odd (7:ℕ) by decide).pow.add_odd oz.pow
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp eo.two_dvd
  have hl := Nat.pow_le_pow_right (show 0 < 7 by decide) hu
  rw [pow_one] at hl
  omega


lemma base_unit {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : (7^x+y^7).Prime) :
    y % 7 ≠ 0 := by
  intro h
  have d : 7 ∣ 7^x+y^7 := dvd_add (dvd_pow (dvd_refl 7) hx.ne')
    (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide : 7 ≠ 0))
  have hl := Nat.pow_le_pow_right (show 0 < 7 by decide) hx
  rw [pow_one] at hl
  have hm := pow_pos hy 7
  rcases hp.eq_one_or_self_of_dvd _ d with e|e <;> omega

lemma no_six {z : ℕ} (hz : 2 ∣ z) (hp : (z^7+1).Prime) : False := by
  have hz2 : 2 ≤ z := by
    by_contra! h
    have e : z = 0 := by omega
    rw [e] at hp
    exact hp.ne_one (by decide)
  have dz := (show Odd (7:ℕ) by decide).add_dvd_pow_add_pow (z : ℤ) 1
  rw [one_pow] at dz
  have d : z+1 ∣ z^7+1 := by exact_mod_cast dz
  have lt : z < z^7 := by
    have h := Nat.pow_lt_pow_right hz2 (show 1 < 7 by decide)
    rwa [pow_one] at h
  rcases hp.eq_one_or_self_of_dvd _ d with e|e <;> omega

lemma residue {x y : ℕ} (hx : 0 < x) (hy : 2 ∣ y) :
    (7^x+y^7)%16 = (if x%2 = 0 then 1 else 7) ∧
    (7^x+y^7)%49 = ((if x = 1 then 7 else 0)+(y%7)^7)%49 := by
  have h16 := period 16 2 x (by decide)
  have h0 := even7 hy
  have h49 := mod49 y
  constructor
  · rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e | e <;> rw [e] at h16 <;> norm_num at h16 <;> split <;> omega
  · by_cases h : x=1
    · rw [if_pos h,h,pow_one]
      omega
    · have h7 : 7^x%49 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 7 (show 2 ≤ x by omega))
      rw [if_neg h]
      omega

lemma classify {x y u z g : ℕ} (hx : 0 < x) (hu : 0 < u) (hy : 2 ∣ y) (hz : 2 ∣ z)
    (yn : y%7 ≠ 0) (zn : z%7 ≠ 0) (hg : 0 < g) (lt : g < 42)
    (eq : 7^u+z^7 = 7^x+y^7+g) :
    (g = 6 ∧ u = 1) ∨ (g = 10 ∧ x = 1 ∧ 2 ∣ u) ∨
    (g = 32 ∧ 2 ≤ x ∧ 2 ≤ u ∧ ((y%7 = 4 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 3))) ∨
    (g = 38 ∧ 2 ≤ x ∧ ((u = 1 ∧ ((y%7 = 5 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 2))) ∨
      (2 ≤ u ∧ y%7 = 2 ∧ z%7 = 5))) := by
  obtain ⟨px,py⟩ := residue hx hy
  obtain ⟨qu,qz⟩ := residue hu hz
  have ij := (show (7^u+z^7)%49 = (7^x+y^7+g)%49 by rw [eq])
  rw [qz, Nat.add_mod (7^x+y^7) g, py, Nat.mod_add_mod] at ij
  by_cases hx1 : x = 1
  · rw [if_pos hx1] at ij
    by_cases hu1 : u = 1
    · have := even7 hy
      have := even7 hz
      rw [hu1,hx1] at eq
      omega
    rw [if_neg hu1] at ij
    have tab : ∀ i j : Fin 7, ∀ d ∈ [10,16,26,32],
        (0+j.val^7)%49 = (7+i.val^7+d%49)%49 → d = 10 := by decide +kernel
    have gs : g ∈ [10,16,26,32] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      split at px <;> split at qu <;> omega
    have hg10 := tab ⟨y%7,by omega⟩ ⟨z%7,by omega⟩ g gs ij
    right; left
    exact ⟨hg10,hx1,by split at px <;> split at qu <;> omega⟩
  rw [if_neg hx1] at ij
  by_cases hu1 : u = 1
  · rw [if_pos hu1] at ij
    have tab : ∀ i j : Fin 7, ∀ d ∈ [6,16,22,32,38],
        i.val ≠ 0 → j.val ≠ 0 → (7+j.val^7)%49 = (0+i.val^7+d%49)%49 →
        d = 6 ∨ (d = 38 ∧ ((i.val = 5 ∧ j.val = 1) ∨ (i.val = 6 ∧ j.val = 2))) := by
      decide +kernel
    have gs : g ∈ [6,16,22,32,38] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      split at px <;> split at qu <;> omega
    rcases tab ⟨y%7,by omega⟩ ⟨z%7,by omega⟩ g gs yn zn ij with h|⟨h,r⟩
    · exact Or.inl ⟨h,hu1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h,by omega,Or.inl ⟨hu1,r⟩⟩))
  rw [if_neg hu1] at ij
  have tab : ∀ i j : Fin 7, ∀ d ∈ [6,10,16,22,26,32,38],
      (0+j.val^7)%49 = (0+i.val^7+d%49)%49 →
      (d = 32 ∧ ((i.val = 4 ∧ j.val = 1) ∨ (i.val = 6 ∧ j.val = 3))) ∨
      (d = 38 ∧ i.val = 2 ∧ j.val = 5) := by decide +kernel
  have gs : g ∈ [6,10,16,22,26,32,38] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at px <;> split at qu <;> omega
  right; right
  rcases tab ⟨y%7,by omega⟩ ⟨z%7,by omega⟩ g gs ij with ⟨h,r⟩|⟨h,r⟩
  · exact Or.inl ⟨h,by omega,by omega,r⟩
  · exact Or.inr ⟨h,by omega,Or.inr ⟨by omega,r⟩⟩

lemma powers {x y u z g : ℕ} (hy : 2 ∣ y) (hz : 2 ∣ z)
    (eq : 7^u+z^7 = 7^x+y^7+g) :
    (g = 32 → (x%2 = 1 ∧ u%16 = (x+4)%16) ∨ (x%2 = 0 ∧ u%16 = (x+12)%16)) ∧
    (g = 38 → x%2 = 0 ∧ (x+u)%16 = 5) := by
  have he := even7 hy
  have hf := even7 hz
  have a := period 128 16 x (by decide)
  have b := period 128 16 u (by decide)
  have t : ∀ i j : Fin 16,
      ((7^i.val+32)%128 = 7^j.val%128 →
        (i.val%2 = 1 ∧ j.val = (i.val+4)%16) ∨ (i.val%2 = 0 ∧ j.val = (i.val+12)%16)) ∧
      ((7^i.val+38)%128 = 7^j.val%128 → i.val%2 = 0 ∧ (i.val+j.val)%16 = 5) := by
    decide +kernel
  obtain ⟨h,k⟩ := t ⟨x%16,by omega⟩ ⟨u%16,by omega⟩
  dsimp only at h k
  constructor
  · intro hg
    specialize h (by omega)
    rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16),Nat.mod_add_mod,Nat.mod_add_mod] at h
    exact h
  · intro hg
    specialize k (by omega)
    rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16),Nat.mod_add_mod,Nat.add_mod_mod] at k
    exact k

theorem narrow {x y u z g : ℕ} (hx : 0 < x) (hu : 0 < u) (hy : 0 < y) (hz : 0 < z)
    (hp : (7^x+y^7).Prime) (hq : (7^u+z^7).Prime)
    (hg : 0 < g) (lt : g < 42) (eq : 7^u+z^7 = 7^x+y^7+g) :
    (g = 32 ∧ 2 ≤ x ∧ 2 ≤ u ∧ ((y%7 = 4 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 3))) ∨
    (g = 38 ∧ 2 ≤ x ∧ ((u = 1 ∧ ((y%7 = 5 ∧ z%7 = 1) ∨ (y%7 = 6 ∧ z%7 = 2))) ∨
      (2 ≤ u ∧ y%7 = 2 ∧ z%7 = 5))) := by
  have ey := base_even hx hp
  have ez := base_even hu hq
  rcases classify hx hu ey ez (base_unit hx hy hp) (base_unit hu hz hq) hg lt eq with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl,he⟩ | h
  · rw [pow_one] at eq
    exact (no_six ez (by rwa [show z^7+1 = 7^x+y^7 by omega])).elim
  · rw [pow_one] at eq
    exact (no17 (y := y) (z := z) he (by omega)).elim
  · exact h

/-- This pairwise result is independent of every open hypothesis. -/
theorem short_gap {p q g : ℕ} (hp : IsTerm p) (hq : IsTerm q)
    (hg : 0 < g) (lt : g < 42) (eq : q = p+g) : g = 32 ∨ g = 38 := by
  obtain ⟨pp,x,y,hx,hy,rfl⟩ := hp
  obtain ⟨pq,u,z,hu,hz,rfl⟩ := hq
  exact (narrow hx hu hy hz pp pq hg lt eq).imp And.left And.left

theorem main : H1 → H2 → H3 → OMA.R_oeis_a250844_R1.H1 := by
  intro inf no32 no38 n
  have lt : a n < a (n+1) := Nat.nth_strictMono inf (Nat.lt_succ_self n)
  have p : IsTerm (a n) := Nat.nth_mem_of_infinite inf n
  have q : IsTerm (a (n+1)) := Nat.nth_mem_of_infinite inf (n+1)
  obtain ⟨pp,x,y,hx,hy,ep⟩ := p
  obtain ⟨pq,u,z,hu,hz,eq⟩ := q
  rw [ep] at pp
  rw [eq] at pq
  have ey := base_even hx pp
  have ez := base_even hu pq
  by_contra! h
  let g := a (n+1)-a n
  have gap : 7^u+z^7 = 7^x+y^7+g := by omega
  obtain ⟨left,right⟩ := powers ey ez gap
  rcases narrow hx hu hy hz pp pq (show 0 < g by omega) (by omega) gap with
    ⟨e,hx',hu',bases⟩ | ⟨e,hx',bases⟩
  · exact no32 x y u z hx' hu' hy hz ey ez bases (left e) pp pq (by omega)
  · exact no38 x y u z hx' hu hy hz ey ez bases (right e).1 (right e).2 pp pq (by omega)

end OMA.R_oeis_a250844_R1_H1_R2
