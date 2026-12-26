import OMAStatements.S_single_axiom_implication_negation_21

/-!
# A21 via two rules for negation

Source: Fitelson and Walsh, section 1.3, https://fitelson.org/new_shortest_single_axioms.pdf
Credit: @djinyus. The calculation of disjunction symmetry uses EugeneDraitsev's
argument in Left to Solve note 3161215. The initial ten detachments are from
our first reduction, PR #370554.

Write Bx = x → ¬x and U(x,y) = Bx → y. Our goals are two rules on theorems.
* H1 takes x → y to By → ¬x.
* H2 takes By → ¬x to By → Bx.

Together these assert admissibility of contraposition with B. Using the
disjunction calculation below we derive transitivity of provable implications.
From transitivity we prove completeness by finite refinements of a falsifying
condition. Each of the two rules is necessary by classical validity of its
corresponding conditional.
-/
namespace OMA.R_single_axiom_implication_negation_21_R2
open OMA.S_single_axiom_implication_negation_21 F

def H1 : Prop := ∀ x y : F, Thm A21 (C x y) → Thm A21 (C (C y (N y)) (N x))
def H2 : Prop := ∀ x y : F, Thm A21 (C (C y (N y)) (N x)) →
  Thm A21 (C (C y (N y)) (C x (N x)))

/-- The five independent choices in the original axiom. -/
lemma axiom21 (p q r s t : F) :
    Thm A21 (C (C (C p (N q)) r) (C (C (C (C s (N s)) t) (C r q)) (C s q))) :=
  Thm.ax (fun i => match i with | 0 => p | 1 => q | 2 => r | 3 => s | _ => t)

-- A finite detachment certificate for weakening and the conflict rule.
lemma cd1 (x0 x1 x2 x3 x4 x5 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C (C (C (C x2 (N x2)) x3) (C (N x4) x5)) (C x2 x5)) x4)) (C x0 x4)) :=
  Thm.mp (axiom21 (C x0 (N x5)) x4 (C (C (C (C x2 (N x2)) x3) (C (N x4) x5)) (C x2 x5)) x0 x1)
    (axiom21 x0 x5 (N x4) x2 x3)

lemma cd2 (x0 x1 : F) : Thm A21 (C x0 (C (C x1 (N x1)) x0)) :=
  Thm.mp (cd1 x0 x1 x1 (N (C x1 (N x1))) (C (C x1 (N x1)) x0) x0)
    (axiom21 x0 x0 x1 (C x1 (N x1)) (C (N (C (C x1 (N x1)) x0)) x0))

lemma cd3 (x0 x1 x2 : F) : Thm A21 (C (C x0 (N x0)) (C x1 (C (C x2 (N x2)) x1))) :=
  Thm.mp (cd2 (C x1 (C (C x2 (N x2)) x1)) x0)
    (cd2 x1 x2)

lemma cd4 (x0 x1 x2 x3 : F) : Thm A21 (C (C x0 (N x0)) (C (C x1 (N x1)) (C x2 (C (C x3 (N x3)) x2)))) :=
  Thm.mp (cd2 (C (C x1 (N x1)) (C x2 (C (C x3 (N x3)) x2))) x0)
    (cd3 x1 x2 x3)

lemma cd5 (x0 x1 x2 x3 x4 x5 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C (C x2 (N x2)) (C x3 (C (C x4 (N x4)) x3))) x5)) (C x0 x5)) :=
  Thm.mp (axiom21 x5 x5 (C (C x2 (N x2)) (C x3 (C (C x4 (N x4)) x3))) x0 x1)
    (cd4 x5 x2 x3 x4)

lemma cd6 (x0 x1 x2 : F) : Thm A21 (C (C (C x0 (N x0)) x1) (C x2 (C (C x0 (N x0)) x1))) :=
  Thm.mp (cd5 (C (C x0 (N x0)) x1) x1 (C x2 (N x2)) x1 x0 (C x2 (C (C x0 (N x0)) x1)))
    (axiom21 (C (C x0 (N x0)) x1) (C (C x0 (N x0)) x1) x1 x2 (N (C x2 (N x2))))

lemma conflict (x0 x1 : F) : Thm A21 (C x0 (C (C x0 (N x0)) x1)) :=
  Thm.mp (cd1 x0 x1 x0 x0 (C (C x0 (N x0)) x1) x0)
    (cd6 x0 x1 (C (C (C (C x0 (N x0)) x0) (C (N (C (C x0 (N x0)) x1)) x0)) (C x0 x0)))

lemma cd8 (x0 x1 x2 : F) : Thm A21 (C (C x0 (N x0)) (C x1 (C (C x1 (N x1)) x2))) :=
  Thm.mp (cd2 (C x1 (C (C x1 (N x1)) x2)) x0)
    (conflict x1 x2)

lemma cd9 (x0 x1 x2 x3 x4 : F) : Thm A21 (C (C (C (C x0 (N x0)) x1) (C (C x2 (C (C x2 (N x2)) x3)) x4)) (C x0 x4)) :=
  Thm.mp (axiom21 x4 x4 (C x2 (C (C x2 (N x2)) x3)) x0 x1)
    (cd8 x4 x2 x3)

lemma weakening (x0 x1 : F) : Thm A21 (C x0 (C x1 x0)) :=
  Thm.mp (cd9 x0 (C (C (C x1 (N x1)) x0) (N (C (C x1 (N x1)) x0))) (C (C x1 (N x1)) x0) x0 (C x1 x0))
    (axiom21 x0 x0 (C (C (C x1 (N x1)) x0) (N (C (C x1 (N x1)) x0))) x1 x0)

theorem main : H1 → H2 → type_of% @OMA.S_single_axiom_implication_negation_21.main := by
  classical
  intro h₁ h₂
  let D := Thm A21
  let B (x : F) := C x (N x)
  let U (x y : F) := C (B x) y
  let G (x y : F) := D (C x y)
  let H (x y : F) := D (U x y)
  have pad (x : F) {y : F} (h : D y) : G x y := Thm.mp (weakening y x) h
  have ident (x : F) : G x x :=
    Thm.mp (Thm.mp (axiom21 x x (B (B (B x))) x (N (B x)))
      (conflict (B x) (N (B (B x))))) (conflict (B (B x)) x)
  have flip {q r : F} (h : H q r) : H r q := by
    let a := C q (C q q)
    have ha : D a := weakening q q
    exact Thm.mp (Thm.mp (axiom21 q q r (B r) (C a q)) h)
      (Thm.mp (axiom21 q q a r (N (B r))) (pad _ ha))
  have split {s t r q : F} (h : H r q) (m : G (U s t) (C r q)) : G s q :=
    Thm.mp (Thm.mp (axiom21 q q r s t) (flip h)) m
  have collapse {r q : F} (h : H r q) (g : G r q) : D q :=
    Thm.mp (split (s := C q (C q q)) (t := q) h (pad _ g)) (weakening q q)
  have absorb {r q : F} (h : H r q) : G (C r q) q :=
    split (t := N (B (C r q))) h (flip (ident (B (C r q)) : H (C r q) (B (C r q))))

  have project {s q : F} (h : H (B s) q) : G s q :=
    split (r := B s) (t := q) h (ident _)
  have peel {s t q : F} (h : H (B (U s t)) q) : G s q :=
    split (r := B (U s t)) (t := t) h (conflict (U s t) q)
  have rev {x y : F} (h : G x y) : G (B y) (B x) := h₂ x y (h₁ x y h)
  have lift {x y : F} (h : G x y) : H (B x) y := flip (rev h)

  -- To compose x → y with y → z, compare U(x,y) and U(y,z).
  -- The auxiliary disjunction w follows from y and disjoins with y.
  have tr {x y z : F} (xy : G x y) (yz : G y z) : G x z := by
    let a := U x y
    let b := U y z
    let w := U b (B a)
    have yw : G y w := peel (s := y) (t := z) (lift (conflict b (B a)))
    have aw : H a w := weakening (B a) (B b)
    have wa : H (B (B w)) a := lift (x := B w) (flip aw)
    have wy : H w y :=
      split (s := B w) (t := N (B (B w))) (r := B x) (lift xy) wa
    have hw : D w := collapse (flip wy) yw
    have ab : G a b := project (flip (show H b (B a) from hw))
    exact split (r := B y) (t := y) (lift yz) ab

  -- Complete the argument using transitivity.
  have bb (x : F) : G (B (B x)) x := flip (ident (B x) : H x (B x))
  have swap {s r q : F} (h : G s (C r q)) : G r (C s q) := by
    let t := N (B s)
    let m := C (U s t) (C r q)
    have hm : D m := tr (bb s) h
    have g : G r (C m (C s q)) := tr (weakening r (B q)) (axiom21 q q r s t)
    exact tr g (absorb (flip (pad _ hm)))
  let alive (u : F) : Prop := ¬ D (B u)
  have zero {w x : F} (h : G w x) (k : G w (B x)) : D (B w) :=
    Thm.mp (absorb (r := w) (q := B w) (ident (B w))) (tr k (rev h))
  have below {x y : F} (h : ¬ G x y) : ∃ w, alive w ∧ G w x ∧ G w (B y) :=
    ⟨B (C x y), fun hn => h (Thm.mp (bb (C x y)) hn),
      flip (swap (conflict x y) : H x (C x y)), rev (weakening y x)⟩
  have det {w x y : F} (h : G w (C x y)) (k : G w x) : G w y := by
    have a : G (B (C w y)) w := flip (swap (conflict w y) : H w (C w y))
    exact Thm.mp (bb (C w y)) (zero a (rev (tr k (swap h))))
  have negC {w x y : F} (h : G w x) (k : G w (B y)) : G w (B (C x y)) := by
    by_contra hn
    obtain ⟨u, hu, uw, ui⟩ := below hn
    exact hu (zero (det (tr ui (bb (C x y))) (tr uw h)) (tr uw k))
  have excluded (x : F) : H x (N x) := by
    -- N x is below B x, and x below B(B x). To obtain x ∨ N x directly,
    -- take a true a, then (a → N x) → N x is an absorption instance.
    let a := C x (C x x)
    have ha : D a := weakening x x
    have h : G (C a (N x)) (N x) := absorb (flip (pad _ ha))
    have h' : H (N x) x := by
      exact Thm.mp (Thm.mp (axiom21 a x (N x) (B (N x)) (C a x)) h)
        (Thm.mp (axiom21 x x a (N x) (N (B (N x)))) (pad _ ha))
    exact flip h'

  -- Decide every variable of the chosen formula. Every refinement preserves
  -- decisions already made, so each connective is evaluated classically.
  let e (w : F) (i : Nat) : Bool := decide (G w (v i))
  let good (w a : F) := if a.val (e w) then G w a else G w (B a)
  have bit (b : Bool) : b = false ∨ b = true := by cases b <;> simp
  have refineAt (a w : F) (hw : alive w) :
      ∃ z, alive z ∧ G z w ∧ ∀ u, alive u → G u z → good u a := by
    induction a generalizing w with
    | v n =>
      by_cases h : G w (v n)
      · refine ⟨w, hw, ident w, fun u _ k => ?_⟩
        have g := tr k h
        simp [good, F.val, e, g]
      · obtain ⟨z, hz, zw, zn⟩ := below h
        refine ⟨z, hz, zw, fun u hu k => ?_⟩
        have g := tr k zn
        have ng : ¬ G u (v n) := fun h' => hu (zero h' g)
        simp [good, F.val, e, ng, g]
    | N a ih =>
      obtain ⟨z, hz, zw, hyp⟩ := ih w hw
      refine ⟨z, hz, zw, fun u hu k => ?_⟩
      have g := hyp u hu k
      rcases bit (a.val (e u)) with ha | ha <;> simp [good, F.val, ha] at g ⊢
      · exact tr g (absorb (excluded a))
      · exact tr g (tr (conflict a (N (B a))) (rev (weakening (N a) a)))
    | C a b iha ihb =>
      obtain ⟨y, hy, yw, f⟩ := iha w hw
      obtain ⟨z, hz, zy, g⟩ := ihb y hy
      refine ⟨z, hz, tr zy yw, fun u hu k => ?_⟩
      have ha := f u hu (tr k zy)
      have hb := g u hu k
      rcases bit (a.val (e u)) with pa | pa <;> rcases bit (b.val (e u)) with pb | pb <;>
        simp [good, F.val, pa, pb] at ha hb ⊢
      · exact tr ha (swap (conflict a b))
      · exact tr hb (weakening b a)
      · exact negC ha hb
      · exact tr hb (weakening b a)

  intro a ha
  by_contra hn
  have hw : alive (B a) := fun h => hn (Thm.mp (bb a) h)
  obtain ⟨z, hz, zb, f⟩ := refineAt a (B a) hw
  have g : G z a := by simpa [good, ha] using f z hz (ident z)
  exact hz (zero g zb)

end OMA.R_single_axiom_implication_negation_21_R2
