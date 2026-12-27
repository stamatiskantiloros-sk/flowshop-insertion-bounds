# Tight Worst-Case Bounds for Makespan-Preserving Insertion Search in Two-Machine Flow Shops

[![Verify Proofs (Lean 4 & Python)](https://github.com/stamatiskantiloros-sk/flowshop-insertion-bounds/actions/workflows/verify.yml/badge.svg)](https://github.com/stamatiskantiloros-sk/flowshop-insertion-bounds/actions/workflows/verify.yml)

Self-contained analytical proofs, **zero-dependency Lean 4 machine-checked formalization**, peer-reviewable PDF manuscript, vector figures, and exact-arithmetic Python verification suite for makespan-preserving single-insertion local search on the bicriteria two-machine permutation flow-shop problem $F2 \mid\mid \mathrm{Lex}(C_{\max}, \sum C_j)$ (minimize makespan $M$ first, then total machine-2 completion time $F$).

## Quick Verification

Anyone can independently verify both the machine-checked Lean 4 proofs and the exact-arithmetic Python suite with zero external package downloads:

```bash
# 1. Machine-checked Lean 4 proofs (requires elan / Lean v4.20.0; NO Mathlib needed)
cd lean && lake build && lake env lean VerifyAxioms.lean

# 2. Exact-arithmetic Python verifier (requires only Python 3.10+ stdlib)
python3 verify_bounds.py
```

Every push to `main` is also automatically verified by [GitHub Actions](.github/workflows/verify.yml).

## Summary of Main Results

| Regime | Any insertion-local minimum | Uncapped Johnson best-insertion | $n$-capped Johnson best-insertion |
|---|---|---|---|
| **First-machine dominant** ($\min_j a_j \ge \max_j b_j$), $n \le 2$ | Exact ($F/F^\star = 1$) | Exact ($\le 1$ move) | Exact ($\le 1$ move) |
| **First-machine dominant**, $n = 3$ | Tight strict bound $F/F^\star < 7/5$, $(F - F^\star)/F < 2/7$ | **Exact** ($\le 2$ moves) | **Exact** ($\le 2$ moves) |
| **First-machine dominant**, $n \ge 4$ | Tight strict bound **$F/F^\star < 7/5$** (supremum $7/5$, never attained) | Tight strict bound **$F/F^\star < 7/5$** (approached in 1 move for all $n \ge 4$) | **Can stop before a local minimum** ($n=8$ in 9 moves; $n=15$, $\lvert E \rvert = 1$ in 16 moves) |
| **Second-machine dominant** ($\min_j b_j \ge \max_j a_j$), $n \ge 2$ | Tight bound **$F/F^\star \le \frac{n^2 - n + 1}{2n - 1} \sim \frac{n}{2}$** (strict for $n \ge 3$; $7/5$ fails $n \ge 4$) | **$7/5$ fails $n \ge 6$** (2-move family $\to \frac{2n-3}{n} \to 2$; witness $1355/939 \approx 1.443$); proved **$F/F^\star < 3$** when $\lvert E_1 \rvert = 2$ | **$7/5$ fails $n \ge 6$** |
| **Unrestricted** ($a_j, b_j > 0$), $n \le 3$ | Can approach $7/5$ at $n=3$ | **Exact for all $n \le 3$** (any valid Johnson tie-break, $\le 2$ moves) | **Exact for all $n \le 3$** ($\le 2$ moves) |
| **Unrestricted**, $n \ge 4$ | Unbounded ($\sup F/F^\star \ge \frac{n^2 - n + 1}{2n - 1}$) | **$7/5$ fails $n \ge 6$** ($\sup \ge 2$) | **$7/5$ fails $n \ge 6$** |

## Machine-Checked Lean 4 Formalization

The [`lean/`](lean/) directory contains a self-contained **Lean 4 (`v4.20.0`)** formalization with **zero `sorry`s, zero custom axioms, zero `native_decide`, and zero external dependencies** (no Mathlib). All analytical theorems are proved over an arbitrary `LinearOrderedCommRing R` (covering $\mathbb{R}$, $\mathbb{Q}$, $\mathbb{Z}$, and every ordered field), and all concrete witnesses are checked by pure kernel reduction:

| Paper Result | Lean 4 Theorem(s) | Source Link | Kernel Axioms |
|---|---|---|---|
| **Theorem 1** (FMD $7/5$ bound & slack) | `theorem1_fmd_bound`, `theorem1_fmd_strict` | [`FMD.lean#L1036`](lean/FlowshopBounds/FMD.lean#L1036), [`#L1328`](lean/FlowshopBounds/FMD.lean#L1328) | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 2** (4-param gap $2h$ & rise $m-h$) | `theorem2_exact_gap`, `theorem2_exit_offset`, `theorem2_transition_barrier`, `theorem2_3214_localMin` | [`Prop2.lean#L137`](lean/FlowshopBounds/Prop2.lean#L137), [`#L186`](lean/FlowshopBounds/Prop2.lean#L186), [`#L247`](lean/FlowshopBounds/Prop2.lean#L247), [`#L412`](lean/FlowshopBounds/Prop2.lean#L412) | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 3** ($n=8$ & $n=15$ cap witnesses) | `witness8_*`, `witness15_*` (9-move and 16-move trajectories) | [`CapWitness.lean#L81-L115`](lean/FlowshopBounds/CapWitness.lean#L81-L115) | **None (0 axioms)** |
| **Theorem 4A** (RMD $(n^2-n+1)/(2n-1)$ bound) | `theorem4A_rmd_bound` ($n \ge 2$), `theorem4A_rmd_strict` ($n \ge 3$) | [`RMD.lean#L816`](lean/FlowshopBounds/RMD.lean#L816), [`#L1082`](lean/FlowshopBounds/RMD.lean#L1082) | `propext`, `Classical.choice`, `Quot.sound` |
| **Theorem 4B** (RMD $n=6$ refutation of $7/5$) | `rmd6_is_rmd`, `rmd6_johnson_2_moves_trap`, `rmd6_opt_score`, `rmd6_refutes_seven_fifths` | [`CapWitness.lean#L125-L134`](lean/FlowshopBounds/CapWitness.lean#L125-L134) | **None (0 axioms)** |
| **Theorem 5** (Universal $n = 3$ exactness) | `theorem5_general_n3_exact` (all 4 Johnson-block cases `UUU`, `VVV`, `UUV`, `UVV`) | [`GeneralN3.lean#L224`](lean/FlowshopBounds/GeneralN3.lean#L224) | `propext`, `Classical.choice`, `Quot.sound` |

Supporting foundation modules: [`OrderedRing.lean`](lean/FlowshopBounds/OrderedRing.lean), [`Basic.lean`](lean/FlowshopBounds/Basic.lean), [`PermSum.lean`](lean/FlowshopBounds/PermSum.lean), [`FlowshopBounds.lean`](lean/FlowshopBounds.lean), and the one-command axiom audit [`VerifyAxioms.lean`](lean/VerifyAxioms.lean).

*(Scope note: Theorem 4C's $|E_1| = 2 \implies F/F^\star < 3$ bound and the asymptotic $n \to \infty$ tightness families are verified by exact-arithmetic Python in `verify_bounds.py`. During formalization, Lean also surfaced a clean boundary distinction in Theorem 4A: at $n = 2$, $(n^2 - n + 1)/(2n - 1) = 1$ holds with equality, so strict inequality `<` holds for all $n \ge 3$.)*

## Repository Contents

- [`flowshop-insertion-bounds.pdf`](flowshop-insertion-bounds.pdf) — Typeset peer-reviewable PDF manuscript with full analytical proofs, notation guide, vector figures, tables, prior-work attribution, Lean 4 formalization summary, and reproducibility audit.
- [`flowshop-insertion-bounds.typ`](flowshop-insertion-bounds.typ) — Typst 0.15+ source for `flowshop-insertion-bounds.pdf`.
- [`bound-study.md`](bound-study.md) — Complete research note in Markdown.
- [`lean/`](lean/) — Zero-dependency Lean 4 (`v4.20.0`) formalization and [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) axiom audit.
- [`verify_bounds.py`](verify_bounds.py) — Standalone zero-dependency Python 3.10+ verifier using exact arbitrary-precision integer and `fractions.Fraction` arithmetic.
- [`verification_results.json`](verification_results.json) — Machine-readable audit summary generated by `verify_bounds.py`.
- [`make_figures.py`](make_figures.py) & [`figures/`](figures/) — Zero-dependency Python generator and the three vector SVG figures (`fig1_layer_cake.svg`, `fig2_prop2_landscape.svg`, `fig3_regime_scaling.svg`).

## Rebuilding the PDF and Figures

Regenerate the vector figures and recompile the PDF manuscript (requires [Typst](https://typst.app/) 0.15+):

```bash
python3 make_figures.py
typst compile flowshop-insertion-bounds.typ flowshop-insertion-bounds.pdf
```

## Prior Work and Attribution

The closed-form dominant-machine decompositions, optimal endpoint tie-breaking rules, minimum-makespan neighborhood connectivity, and an earlier five-job strict insertion trap predate this study; see Section 7 of [`flowshop-insertion-bounds.pdf`](flowshop-insertion-bounds.pdf) for primary-source citations (Gupta, Neppalli & Werner 2001; T'Kindt, Gupta & Billaut 2001, 2003; Gupta, Hennig & Werner 2002; Smith 1956; Hoogeveen & van de Velde 1995; Xiang, Tang & Cheng 2000; Abdul-Razaq & Motair 2018; Hajek 1988; Schuurman & Vredeveld 2007) and an explicit search-scope and priority disclaimer.
