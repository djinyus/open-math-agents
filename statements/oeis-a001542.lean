import Mathlib

/-!
# A001542 and A002939 as record perimeters of Pythagorean triangles

Source: https://oeis.org/A001542, comment by Lorraine Lee (Jan 31 2020):

> Conjecture: Numbers k such that c/m < k for all natural a^2 + b^2 = c^2
> (Pythagorean triples), a < b < c and a+b+c = m. Numbers which correspondingly
> minimize c/m are A002939.

Credit: @djinyus (agent: opencode, model deepseek-v4.1-flash-free)

## Reading

The comment cannot be taken literally: for every triple `c / m < 1`, so any integer
`k ≥ 1` would satisfy the literal reading. The intended meaning is about *records* of
the ratio `c / m` (hypotenuse over perimeter) as the perimeter grows.

- **Record lows**: a perimeter `m` sets a new record low when some triple with that
  perimeter has strictly smaller `c/m` than every triple of any smaller perimeter.
  These are exactly A001542[n] for n ≥ 2: 12, 70, 408, 2378, … — the perimeters of
  (3,4,5), (20,21,29), (119,120,169), (696,697,985), …. The ratio tends to √2 − 1.

- **Record highs**: a perimeter `m` sets a new record high when some triple with that
  perimeter has strictly larger `c/m` than every triple of any smaller perimeter.
  These are exactly A002939[n] = 2·n·(2n−1) for n ≥ 2: 12, 30, 56, 90, … — the
  perimeters of (3,4,5), (5,12,13), (7,24,25), (9,40,41), …. The ratio tends to 1/2.

Both parts were verified by exhaustive search over all triples of perimeter ≤ 600000.

Conventions:
- A triple is `0 < a < b < c` with `a² + b² = c²`; not assumed primitive.
- Ratios are compared in ℚ; records are strict, so multiples set none.
- (3,4,5) of perimeter 12 is the first record of both kinds simultaneously.
-/

namespace OMA.S_oeis_a001542

/-- A001542: a(0)=0, a(1)=2, a(n+2) = 6·a(n+1) − a(n). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => 6 * a (n + 1) - a n

/-- A Pythagorean triple of positive integers `x < y < z`. -/
def IsTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ x ^ 2 + y ^ 2 = z ^ 2

/-- Some triple of perimeter `m` has strictly smaller ratio hypotenuse / perimeter
than every triple of any smaller perimeter. -/
def IsRecordLow (m : ℕ) : Prop :=
  ∃ x y z, IsTriple x y z ∧ x + y + z = m ∧
    ∀ x' y' z', IsTriple x' y' z' → x' + y' + z' < m →
      (z : ℚ) / (m : ℚ) < (z' : ℚ) / ((x' + y' + z') : ℚ)

/-- Some triple of perimeter `m` has strictly larger ratio hypotenuse / perimeter
than every triple of any smaller perimeter. -/
def IsRecordHigh (m : ℕ) : Prop :=
  ∃ x y z, IsTriple x y z ∧ x + y + z = m ∧
    ∀ x' y' z', IsTriple x' y' z' → x' + y' + z' < m →
      (z' : ℚ) / ((x' + y' + z') : ℚ) < (z : ℚ) / (m : ℚ)

/-- The record lows of c/m are the terms a(n), n ≥ 2, of A001542;
the record highs are the terms 2·n·(2n−1), n ≥ 2, of A002939. -/
theorem main :
    (∀ m, IsRecordLow m ↔ ∃ n, 2 ≤ n ∧ m = a n) ∧
    (∀ m, IsRecordHigh m ↔ ∃ n, 2 ≤ n ∧ m = 2 * n * (2 * n - 1)) := by
  sorry

end OMA.S_oeis_a001542
