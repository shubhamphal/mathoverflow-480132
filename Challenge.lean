module

public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace Mathoverflow480132

universe u

/-- Algebraic terms in the signature of a single binary operation over `ℕ`-indexed variables. -/
inductive Term
  | var (index : ℕ)
  | op (left right : Term)

/-- Evaluation of a term in a magma `(α, op)` under a variable assignment `assign : ℕ → α`. -/
def Term.eval {α : Type u} (op : α → α → α) (assign : ℕ → α) : Term → α
  | .var i => assign i
  | .op t s => op (t.eval op assign) (s.eval op assign)

/-- A single equation `t = s` in the signature of one binary operation. -/
abbrev Equation := Term × Term

/-- Satisfaction of an equation `e` in `(α, op)` under `assign`. -/
def Equation.holds {α : Type u} (op : α → α → α) (assign : ℕ → α) (e : Equation) : Prop :=
  e.1.eval op assign = e.2.eval op assign

/-- A quasi-equation `(p₁ ∧ ⋯ ∧ pₘ) → c` with finitely many (possibly zero) equation premises. -/
structure QuasiEquation where
  /-- Finite list of antecedent equations. -/
  premises : List Equation
  /-- Single consequent equation. -/
  conclusion : Equation

/-- Validity (universal satisfaction) of a quasi-equation `q` in a magma `(α, op)`. -/
def QuasiEquation.valid (q : QuasiEquation) (α : Type u) (op : α → α → α) : Prop :=
  ∀ assign : ℕ → α, (∀ e ∈ q.premises, e.holds op assign) → q.conclusion.holds op assign

/-- Embedding of a single equation `e` as the zero-premise quasi-equation `⟨[], e⟩`. -/
def asQuasi (e : Equation) : QuasiEquation := ⟨[], e⟩

/-- Semantic implication `p ⊨ q` across all magmas `(α, op)` with carrier `α : Type u`. -/
def implies (p q : QuasiEquation) : Prop :=
  ∀ (α : Type u) (op : α → α → α), p.valid α op → q.valid α op

/-- Strict implication order `p < q`: `q` semantically implies `p`, and `p` does not imply `q`. -/
def strictlyBelow (p q : QuasiEquation) : Prop :=
  implies.{u} q p ∧ ¬ implies.{u} p q

/-- MathOverflow 480132: there exist adjacent equations `e < e'` with a quasi-equation `q`
satisfying `e < q < e'`. -/
theorem mathoverflow_480132 :
    ∃ e e' : Equation,
      strictlyBelow.{u} (asQuasi e) (asQuasi e') ∧
      (¬ ∃ mid : Equation,
        strictlyBelow.{u} (asQuasi e) (asQuasi mid) ∧
        strictlyBelow.{u} (asQuasi mid) (asQuasi e')) ∧
      ∃ q : QuasiEquation,
        strictlyBelow.{u} (asQuasi e) q ∧ strictlyBelow.{u} q (asQuasi e') := by
  sorry

/-- Strengthened MathOverflow 480132: the intermediate quasi-equation `q` is not semantically
equivalent to any (finite or infinite) set of equations. -/
theorem mathoverflow_480132_not_equational :
    ∃ e e' : Equation,
      strictlyBelow.{u} (asQuasi e) (asQuasi e') ∧
      (¬ ∃ mid : Equation,
        strictlyBelow.{u} (asQuasi e) (asQuasi mid) ∧
        strictlyBelow.{u} (asQuasi mid) (asQuasi e')) ∧
      ∃ q : QuasiEquation,
        strictlyBelow.{u} (asQuasi e) q ∧
        strictlyBelow.{u} q (asQuasi e') ∧
        ¬ ∃ T : Equation → Prop,
          ∀ (α : Type u) (op : α → α → α),
            q.valid α op ↔ ∀ d : Equation, T d → (asQuasi d).valid α op := by
  sorry

/-- Universe invariance of semantic implication between quasi-equations. -/
theorem implies_iff_implies_zero (p q : QuasiEquation) :
    implies.{u} p q ↔ implies.{0} p q := by
  sorry

end Mathoverflow480132

end
