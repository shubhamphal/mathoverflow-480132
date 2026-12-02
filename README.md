# A Quasi-Equation Strictly Between Adjacent Magma Equations (MathOverflow 480132)

Unconditional, constructive Lean 4 affirmative resolution of
[MathOverflow question 480132](https://mathoverflow.net/questions/480132) (*"Are there two equations
with no equation strictly between them, but at least one quasi-equation between them?"*, October
2024; cross-posted at [Math StackExchange 4977362](https://math.stackexchange.com/questions/4977362)),
accompanied by a standalone AMS LaTeX paper.

## Main Results

In the signature of a single binary operation $*$, write $p < q$ when $q$ semantically implies $p$
across all magmas $(A, *)$ and $p$ does not imply $q$. Setting

$$e : (x_0 * x_1) * x_2 = x_3 * (x_4 * x_5), \qquad e' : x_0 * x_1 = x_2 * x_3,$$

$$q : \bigl(x_0 * x_1 = x_2 * x_3 \;\wedge\; x_0 * x_2 = x_7 * (x_8 * x_9)\bigr) \longrightarrow x_0 * x_1 = x_4 * (x_5 * x_6),$$

we prove uniformly across all universe levels `Type u`:

1. **`Mathoverflow480132.mathoverflow_480132`**: $e < e'$, no single equation $e''$ satisfies
   $e < e'' < e'$, and the quasi-equation $q$ satisfies $e < q < e'$.
2. **`Mathoverflow480132.mathoverflow_480132_not_equational`**: The model class of the interpolating
   quasi-equation $q$ is not axiomatized by any (finite or infinite) set of equations, via an
   explicit $\mathrm{HSP}$-quotient from a $5$-element submagma of a $3$-element model of $q$ onto a
   $4$-element countermodel.
3. **`Mathoverflow480132.implies_iff_implies_zero`**: Semantic implication of quasi-equations over
   `Type u` coincides with semantic implication over `Type 0` via `ULift` and countable
   term-quotient reflection.

All three theorems are completely constructive, depending only on `[propext, Quot.sound]` (zero
`Classical.choice`, zero `sorry`, zero custom axioms, zero `decide` tactic or `native_decide`, and
only two minimal imports `Mathlib.Data.Nat.Notation` and `Mathlib.Tactic.SplitIfs`).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (85 lines).
- `Solution.lean` — re-exports `Mathoverflow480132` for mechanical verification by `lake comparator`.
- `Mathoverflow480132.lean` — complete self-contained Lean 4 proof (812 lines).
- `paper/mathoverflow_480132.tex`, `paper/mathoverflow_480132.pdf` — standalone AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification.
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
