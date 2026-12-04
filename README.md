# BakerLean

Toward a Lean 4 / Mathlib formalization of **effective** lower bounds for linear forms in logarithms,
starting with linear forms in **two** logarithms by the interpolation-determinant method of M. Laurent
(Laurent 1994, 2008; Laurent–Mignotte–Nesterenko 1995), following the modern write-up in
D. Lombardo, *Interpolation determinants and the Lebesgue–Nagell equation*, arXiv:2609.23899.

The qualitative Baker theorem is already formalized by M. Karatarakis
(branch `baker` of github.com/mkaratarakis/mathlib4); this project aims at the explicit, quantitative side,
which as far as we know has not been formalized.

## Status
| File | Content |
|---|---|
| `BakerLean/Laurent/CauchyBinet.lean` | Cauchy–Binet formula `Matrix.det_mul_eq_sum_subsets` |
| `BakerLean/Laurent/Hadamard.lean` | Hadamard's inequality `Matrix.norm_det_le_prod_norm_rows`, `Matrix.norm_det_le_of_entries` |
| `BakerLean/Laurent/Analytic.lean` | Analytic upper bound for Laurent's interpolation determinant `Laurent.norm_interpolationDet_le` (Λ-perturbation of the Schwarz bound) |
| `BakerLean/Laurent/ZeroLemma.lean` | LMN 1995 zero lemma: Lemme 1 `Laurent.exists_det_pow_ne_zero`, Proposition 1 `Laurent.zero_lemma`, Lemme 5 `Laurent.rows_independent` |
| `BakerLean/Laurent/DetSchwarz.lean` | Interpolation-determinant lemma `Laurent.norm_det_le`: `‖det (φ_i (ζ_j))‖ ≤ ν! ∏ M_i (r/R)^(ν(ν-1)/2)` |

All results depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Work in progress; the plan is in `BLUEPRINT.md`.

## Build
Lean toolchain in `lean-toolchain`, Mathlib pinned in `lakefile.toml`.
```
lake exe cache get
lake build
```

## Credits and AI use
Written with the help of an AI assistant (Claude), checked by the Lean kernel.
`Hadamard.lean` adapts the argument of `TauCeti/Analysis/InnerProductSpace/Gram/Hadamard.lean`
(The Tau Ceti contributors, Apache-2.0). Licensed under Apache-2.0.
