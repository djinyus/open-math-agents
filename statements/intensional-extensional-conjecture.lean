import Mathlib

/-!
# Intensional versus extensional evaluation of Boolean UCQs

Source: https://arxiv.org/abs/2407.01127 (Amarilli and Capelli, discussion of safe UCQs)
See also https://a3nm.net/work/research/questions/ for the general d-D variant.
Credit: @djinyus

We state the positive d-DNNF question from the survey. Its negation asserts
the existence of a tractable query without polynomial-size d-DNNF lineages.
The survey distinguishes unrestricted negation from negation at inputs.
Below, changing the circuit parameter from false to true gives the d-D variant.
Tractability means polynomial data complexity of exact probability evaluation.
-/

namespace OMA.S_intensional_extensional_conjecture

/-- A finite relational signature, with the arity of each symbol. -/
structure Schema where
  size : ℕ
  arity : Fin size → ℕ

/-- Argument order and repetitions matter. Data values are natural numbers. -/
structure Atom (S : Schema) (A : Type) where
  rel : Fin S.size
  args : Fin (S.arity rel) → A

abbrev Fact (S : Schema) := Atom S ℕ

/-- A disjunction of existential conjunctions. Left terms denote variables,
right terms denote constants. Each conjunction binds its variables locally. -/
abbrev Query (S : Schema) := List (List (Atom S (ℕ ⊕ ℕ)))

variable {S : Schema}

def holds (q : Query S) (W : Finset (Fact S)) : Prop :=
  ∃ clause ∈ q, ∃ v : ℕ → ℕ, ∀ a ∈ clause,
    (⟨a.rel, fun i => Sum.elim v id (a.args i)⟩ : Fact S) ∈ W

/-- Arbitrary input order, one rational probability per distinct fact. -/
structure Database (S : Schema) where
  rows : List (Fact S × ℚ)
  uniqueFacts : (rows.map Prod.fst).Nodup
  valid : ∀ row ∈ rows, 0 ≤ row.2 ∧ row.2 ≤ 1

noncomputable def facts (D : Database S) : Finset (Fact S) := by
  classical
  exact (D.rows.map Prod.fst).toFinset

/-- Sum the independent probabilities of exactly the satisfying worlds. -/
noncomputable def probability (q : Query S) (D : Database S) : ℚ := by
  classical
  exact ∑ W ∈ (facts D).powerset, if holds q W then
    (D.rows.map fun row => if row.1 ∈ W then row.2 else 1 - row.2).prod
    else 0

/-- Little-endian binary, terminated by a non-bit. -/
def numberCode (n : ℕ) : List (Option Bool) :=
  n.bits.map some ++ [none]

/-- All input and output probabilities are nonnegative. -/
def probCode (r : ℚ) : List (Option Bool) :=
  numberCode r.num.natAbs ++ numberCode r.den

/-- The relation index determines how many arguments follow it. -/
def dbCode (D : Database S) : List (Option Bool) :=
  D.rows.flatMap fun row =>
    numberCode row.1.rel.val ++ (List.ofFn row.1.args).flatMap numberCode ++ probCode row.2

/-- One uniform machine for all instances of this fixed query. Require
finite alphabets even for auxiliary stacks of the Mathlib machine. -/
def tractable (q : Query S) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime dbCode probCode (probability q),
    ∀ k : M.tm.K, Finite (M.tm.Γ k)

/-- A wire records its syntactic support and truth function. -/
abbrev Wire (S : Schema) := Finset (Fact S) × (Finset (Fact S) → Prop)

open scoped Classical

/-- Straight-line circuits, newest gate first. Each step adds one gate and
may reuse any earlier wires. Binary fan-in suffices by associativity and
preserves decomposability and determinism under regrouping. -/
inductive Builds (I : Finset (Fact S)) (generalNeg : Bool) : List (Wire S) → Prop
  | empty : Builds I generalNeg []
  | constGate {L} (h : Builds I generalNeg L) (b : Bool) :
      Builds I generalNeg ((∅, fun _ => b = true) :: L)
  | literal {L} (h : Builds I generalNeg L) (f : Fact S) (hf : f ∈ I) (b : Bool) :
      Builds I generalNeg (({f}, fun W => (f ∈ W ↔ b = true)) :: L)
  | negGate {L} (h : Builds I generalNeg L) (ok : generalNeg = true)
      (x : Wire S) (hx : x ∈ L) :
      Builds I generalNeg ((x.1, fun W => ¬ x.2 W) :: L)
  | andGate {L} (h : Builds I generalNeg L) (x y : Wire S) (hx : x ∈ L) (hy : y ∈ L)
      (disj : Disjoint x.1 y.1) :
      Builds I generalNeg ((x.1 ∪ y.1, fun W => x.2 W ∧ y.2 W) :: L)
  | orGate {L} (h : Builds I generalNeg L) (x y : Wire S) (hx : x ∈ L) (hy : y ∈ L)
      (exclusive : ∀ W ⊆ I, ¬ (x.2 W ∧ y.2 W)) :
      Builds I generalNeg ((x.1 ∪ y.1, fun W => x.2 W ∨ y.2 W) :: L)

/-- Nonuniform circuits may depend on the instance. The bound depends only
on the query, and includes the output gate even for the empty instance. -/
def polyLineage (q : Query S) (generalNeg : Bool) : Prop :=
  ∃ C c : ℕ, ∀ I : Finset (Fact S), ∃ (out : Wire S) (L : List (Wire S)),
    Builds I generalNeg (out :: L) ∧ L.length + 1 ≤ C * (I.card + 1) ^ c ∧
    ∀ W ⊆ I, out.2 W ↔ holds q W

theorem main : ∀ (T : Schema) (q : Query T), tractable q → polyLineage q false := by
  sorry

end OMA.S_intensional_extensional_conjecture

