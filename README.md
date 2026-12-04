# BakerLean

Toward a Lean 4 / Mathlib formalization of **effective** lower bounds for linear forms in logarithms,
starting with linear forms in **two** logarithms by the interpolation-determinant method of M. Laurent
(Laurent 1994, 2008; Laurent–Mignotte–Nesterenko 1995), following the modern write-up in
D. Lombardo, *Interpolation determinants and the Lebesgue–Nagell equation*, arXiv:2609.23899.

The qualitative Baker theorem is already formalized by M. Karatarakis
(branch `baker` of github.com/mkaratarakis/mathlib4); this project aims at the explicit, quantitative side,
which as far as we know has not been formalized.

## Main result
`Laurent.linearForm_lower_bound_effective` (`BakerLean/Laurent/General.lean`): let `α₁, α₂` be nonzero
elements of a number field `K` of degree `D`, not roots of unity, `λᵢ` logarithms of their images at an
infinite place, `b₁, b₂ ∈ ℕ` with `Λ = b₂ λ₂ - b₁ λ₁ ≠ 0`, and `aᵢ ≥ 1` with `log H(αᵢ) ≤ aᵢ`,
`|λᵢ| + 1 ≤ aᵢ` (`H` = non-normalised multiplicative height, so `log H = D h`). If `E ≥ 0` and
`M bᵢ ≤ e^E` with `M = 451 (4 + DE) a₁ a₂`, then

    |Λ| ≥ exp(-(1015 (4 + DE)² a₁ a₂ + 2 M (a₁ + a₂) + D + 1)).

`linearForm_lower_bound_effective'` takes `E = 2 log(2255 D a₁ a₂ (max(b₁,b₂) + 1))`.
For large `b` this is `log|Λ| ≥ -C D² a₁ a₂ (log b)²`, i.e. the shape `D⁴ h₁ h₂ (log b)²` of
Laurent (2008), with a much worse constant (`C ≈ 4·10⁴` against Laurent's ≈ 25).

## Status
| File | Content |
|---|---|
| `BakerLean/Laurent/CauchyBinet.lean` | Cauchy–Binet formula `Matrix.det_mul_eq_sum_subsets` |
| `BakerLean/Laurent/Hadamard.lean` | Hadamard's inequality `Matrix.norm_det_le_prod_norm_rows`, `Matrix.norm_det_le_of_entries` |
| `BakerLean/Laurent/Analytic.lean` | Analytic upper bound for Laurent's interpolation determinant `Laurent.norm_interpolationDet_le` (Λ-perturbation of the Schwarz bound) |
| `BakerLean/Laurent/ZeroLemma.lean` | LMN 1995 zero lemma: Lemme 1 `Laurent.exists_det_pow_ne_zero`, Proposition 1 `Laurent.zero_lemma`, Lemme 5 `Laurent.rows_independent` |
| `BakerLean/Laurent/DetSchwarz.lean` | Interpolation-determinant lemma `Laurent.norm_det_le`: `‖det (φ_i (ζ_j))‖ ≤ ν! ∏ M_i (r/R)^(ν(ν-1)/2)` |
| `BakerLean/Laurent/Liouville.lean`, `Minor.lean`, `Arithmetic.lean` | Product formula ⇒ Liouville; nonzero minor of Laurent's matrix and its arithmetic lower bound |
| `BakerLean/Laurent/Main.lean`, `DetSchwarzConst.lean`, `Refined.lean` | Main inequality; refined (column-wise) perturbation, `Laurent.linearForm_lower_bound_refined` |
| `BakerLean/Laurent/Simple.lean`, `Recipe.lean` | Reduction of the parameter condition to a log inequality; parameter recipe `ρ = e² X` |
| `BakerLean/Laurent/Counting.lean`, `Explicit.lean` | Distinctness lemmas; explicit/closed-form bounds `linearForm_lower_bound_explicit`, `_closed` |
| `BakerLean/Laurent/LiouvilleBound.lean`, `General.lean` | Liouville bound for small `b`; the main result above |
| `BakerLean/Laurent/TwoThree.lean` | Application: `2^x - 3^y = c` with `0 < \|c\| ≤ 10^6` forces `y < 10^10` (`Laurent.two_pow_sub_three_pow_bound`) |
| `BakerLean/Laurent/TwoThreeReduce.lean` | Reduction: then `y ≤ 36`, `x ≤ 57` (`Laurent.two_pow_sub_three_pow_small`, via the convergent `103768467013/65470613321` of `log 3/log 2`, certified by log series); all solutions for `c = 5, 1, -1, 7, 13` (`Laurent.two_pow_sub_three_pow_eq_five`, ...); **at most two solutions for every `0 < \|c\| ≤ 10^6`** (`Laurent.two_pow_sub_three_pow_at_most_two`) |

All results depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
The constant is far from optimal; the plan is in `BLUEPRINT.md`.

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
