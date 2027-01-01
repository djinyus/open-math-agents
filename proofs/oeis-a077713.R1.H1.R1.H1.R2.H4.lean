import OMAReductions.R_oeis_a077713_R1_H1_R1_H1_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A077713 and https://github.com/lefttosolve2/open-math-agents/pull/428942
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429289 (first residual block)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429338 (second residual block)
-- Credit: @ErwinTxp and @SultanovIlnur (radix-16 modular powering, adapted)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403074
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380307

/-!
For each selected digit d at position k, the proposed prime is
p = d * 10^k + (t mod 10^k). It suffices to show that 2^p mod p differs
from 2. Compute this by scanning the octal digits of p from the
most significant down, reducing after each digit. The kernel checks the
original mask in 76 blocks of 11 positions and nine digits per position.
The 619 selected candidates lie in the interval 1675 ≤ k < 2511.
-/

namespace OMA.A077713ThirdBlock

private def stp (q e j a : ℕ) : ℕ := (a ^ 8 * 2 ^ ((e >>> (3*j)) % 8)) % q

private def fe (q e : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j + 1, a => match a with
    | 0 => fe q e j (stp q e j 0)
    | b + 1 => fe q e j (stp q e j (b + 1))

private theorem fe_succ (q e j a : ℕ) : fe q e (j + 1) a = fe q e j (stp q e j a) := by
  cases a <;> rfl

private theorem fe_spec (q e : ℕ) : ∀ n a, fe q e n a % q = a ^ (8 ^ n) * 2 ^ (e % 8 ^ n) % q := by
  intro n
  induction n with
  | zero => intro a; simp [fe, Nat.mod_one]
  | succ n ih =>
    intro a
    have key : ∀ X Y : ℕ, (X % q) ^ (8 ^ n) * Y % q = X ^ (8 ^ n) * Y % q := by
      intro X Y
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    rw [fe_succ, ih, stp, Nat.shiftRight_eq_div_pow, pow_mul, show (2:ℕ)^3 = 8 by rfl,
        key, Nat.mod_pow_succ]
    congr 1
    ring

private def pw (q e : ℕ) : ℕ := fe q e (Nat.log2 e / 3 + 1) 1 % q

private theorem pw_eq (q e : ℕ) : pw q e = 2 ^ e % q := by
  unfold pw
  rw [fe_spec, one_pow, one_mul]
  congr 2
  apply Nat.mod_eq_of_lt
  calc e < 2 ^ (Nat.log2 e + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (3 * (Nat.log2 e / 3 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 ^ (Nat.log2 e / 3 + 1) := by rw [pow_mul]; norm_num

private theorem composite (p : ℕ) (h : (decide (2 < p) && (pw p p != 2)) = true) :
    ¬ p.Prime := by
  intro hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, pw_eq] at h
  have ff : ((2 ^ p : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((p : ℕ) : ℤ)] := by
    push_cast
    exact Int.ModEq.pow_prime_eq_self hp 2
  rw [Int.natCast_modEq_iff] at ff
  unfold Nat.ModEq at ff
  exact h.2 (ff.trans (Nat.mod_eq_of_lt h.1))

-- These are definitionally the two constants bound by the parent hypothesis.
private def t : ℕ := ((List.range 55).map fun i =>
    let z := 0x3e7ac2ad7fcdb2a5e40ad478214e7439801c005263fee3be92a3e943535b1edf7acb924bcf280562ccc6cbb0c2218bf1b87b98006159c7619a071247cfa0ee7e2466ea3cbf32787ff534f15a5e5779bd4c1c39712e3978737d8a18811af3cf3cb763d9fdb2613 / 30000^i % 30000
    z % 10 * 10^(z / 10)).sum
private def mask : ℕ := 0xc00002000000008001110020441c8004100440000940000200000011887008130001140050800940008800048001040a0410000200000000004200002704080002101c0030000000400020080024018040000828020002402008918c521000200000800080104a0818208400080820001022048080008000021020021001300042400c820210010100004001042600048208401c140802010840840008082041042080a208001404401004000400048810800400800001420820002100c000080006240400448004411410020030000000004201308400000a000200080441010000840850018024840000264002140000000000002010040846840400044a120c0c010001d00000088800640008020010000428002024080040021510010024400020440c0804a000c9000050000000004089004250840400000900001150000aa6002000082158820404000408040800020400200030040114000000006101024240110040040810200802002200200010040040080a06802840002202102001840000000028200108a1200200000012001803010000080a20200d00c00000502082000000c00040480080300021010000000000000800000000001220001000083100400000001810a02010813202200022210110411400050400200000500100000009080000280102402208020c10000180000800002100280010000a0211381000002110010003000092210080000001810000000080002009001aca03200022830255003022a0030a000001102001040120200000000080200001000100200210004002201800124020000081090800027000001102001a44200000808100000121183000008100000060000000

private def test (k d : ℕ) : Bool :=
  let x := t % 10^k
  let bit := 6*(k-1675) + 2*((d-1)/3) + ((x+d)%3-1)
  if (x+d)%3 = 0 then true
  else if mask.testBit bit then
    let p := d*10^k + x
    decide (2 < p) && (pw p p != 2)
  else true

private def block (i : ℕ) : Bool :=
  (List.range 11).all fun j =>
    (List.range 9).all fun r => test (11*i+j+1675) (r+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block0 : block 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block1 : block 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block2 : block 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block3 : block 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block4 : block 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block5 : block 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block6 : block 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block7 : block 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block8 : block 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block9 : block 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block10 : block 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block11 : block 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block12 : block 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block13 : block 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block14 : block 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block15 : block 15 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block16 : block 16 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block17 : block 17 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block18 : block 18 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block19 : block 19 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block20 : block 20 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block21 : block 21 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block22 : block 22 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block23 : block 23 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block24 : block 24 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block25 : block 25 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block26 : block 26 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block27 : block 27 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block28 : block 28 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block29 : block 29 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block30 : block 30 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block31 : block 31 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block32 : block 32 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block33 : block 33 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block34 : block 34 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block35 : block 35 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block36 : block 36 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block37 : block 37 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block38 : block 38 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block39 : block 39 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block40 : block 40 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block41 : block 41 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block42 : block 42 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block43 : block 43 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block44 : block 44 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block45 : block 45 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block46 : block 46 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block47 : block 47 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block48 : block 48 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block49 : block 49 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block50 : block 50 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block51 : block 51 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block52 : block 52 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block53 : block 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block54 : block 54 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block55 : block 55 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block56 : block 56 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block57 : block 57 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block58 : block 58 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block59 : block 59 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block60 : block 60 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block61 : block 61 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block62 : block 62 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block63 : block 63 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block64 : block 64 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block65 : block 65 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block66 : block 66 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block67 : block 67 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block68 : block 68 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block69 : block 69 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block70 : block 70 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block71 : block 71 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block72 : block 72 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block73 : block 73 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block74 : block 74 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block75 : block 75 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem checked (i : ℕ) (hi : i < 76) : block i = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75

private theorem covered (k d : ℕ) (hk : 1675 ≤ k) (hu : k < 2511)
    (hd : 1 ≤ d) (he : d ≤ 9) : test k d = true := by
  have h := checked ((k-1675)/11) (by omega)
  unfold block at h
  have row := List.all_eq_true.mp h ((k-1675)%11) (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row (d-1) (List.mem_range.mpr (by omega))
  rw [show 11*((k-1675)/11)+(k-1675)%11+1675 = k by omega,
      show d-1+1 = d by omega] at entry
  exact entry

end OMA.A077713ThirdBlock

open OMA.A077713ThirdBlock

theorem OMA.solution : OMA.R_oeis_a077713_R1_H1_R1_H1_R2.H4 := by
  intro k d hk hu hd he x nz selected
  have h := covered k d hk hu hd he
  change (t % 10^k + d)%3 ≠ 0 at nz
  change mask.testBit (6*(k-1675) + 2*((d-1)/3) + ((t%10^k+d)%3-1)) = true at selected
  simp only [test, nz, if_false, selected, if_true] at h
  exact composite _ h
