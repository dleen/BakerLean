# Blueprint: explicit lower bound for linear forms in two logarithms (Laurent's method) — 2026-12-04

Goal: first formalized EFFECTIVE (explicit-constant) lower bound for a linear form in logarithms.
Λ = b₂ log α₂ − b₁ log α₁ ≠ 0 ⇒ log|Λ| ≥ −C · D⁴ · (max(log b′ + c₀, c₁))² · log A₁ · log A₂
(shape of Laurent 2008 Cor. 1, C = 25.2 there; we accept a worse constant).

## Sources (what was actually read)
- PRIMARY: Lombardo, arXiv 2609.23899 (Sep 2026), §3–§4: a complete, modern write-up of Laurent's interpolation-
  determinant method in the case of two REAL logarithms in Q(√D). Read up to the start of the proof of Prop 4.28;
  §4.4 (combining bounds) unread. IMPORTANT: it says Laurent found a flaw in the earlier analytic argument; the
  analytic bound there (Bernstein ellipses, two radii q₀ > q₁) is new. Follow Lombardo's analytic lemma, not the old one.
- Not read (paywalled/unreachable): Laurent 2008 (Acta Arith. 133), Laurent–Mignotte–Nesterenko 1995 (JNT 55),
  Gouillon 2006 (JTNB 18, open access, server down today — retry). Need Laurent 2008 §§ for the general statement:
  user may need to fetch the PDF.

## Scope decisions
- v1: α₁, α₂ real, > 0, multiplicatively independent, in a number field K of degree D; b₁, b₂ positive integers.
  (Lombardo's setting is D = 2 with special α; we generalise his skeleton. Complex logs: v2.)
- v1 proves a "Main technical theorem" with free parameters (K, L, R, S, q₀, q₁, …) under explicit inequalities,
  then ONE corollary with concrete parameter choice. Constant optimisation is not a goal.
- Ineffective shortcuts forbidden: every constant must be a closed real expression.

## Dependency graph (phases; ✓ = in Mathlib, ~ = partial, ✗ = to build)

### Phase 0: linear-algebra & combinatorics infrastructure (independent, upstreamable)
- 0.1 ✓ DONE 2026-12-04: baker-lean/BakerLean/Laurent/CauchyBinet.lean, `Matrix.det_mul_eq_sum_subsets` (std axioms). Direct proof; Mathlib reviewers want exterior-power proof (PRs 40473, 44209 closed) — do not PR as is.
- 0.2 ✓ DONE 2026-12-04: baker-lean/BakerLean/Laurent/Hadamard.lean, `Matrix.norm_det_le_prod_norm_rows`, `Matrix.norm_det_le_of_entries` (RCLike, std axioms). Adapted from Tau Ceti (Apache-2.0, credited).
- 0.3 ✗ Lombardo Lemma 3.8: multiset of c copies of 0..M−1, T = Mc: (sum of q largest) − (sum of q smallest) ≤ q(T−q)/c.
- 0.4 ✗ Lemma 3.4: Σ_{j₁<…<j_ν} q^{−Σj} ≤ q^{−C(ν,2)} (1−q^{−1})^{−ν}.
- 0.5 ✗ Lemma 3.7: (2/(K(K−1))) Σ_{j<K} log j! ≥ log K − 3/2 − (log K + ½)/K  (Stirling-type; Mathlib has Stirling ✓).
- 0.6 ~ Vandermonde ✓ (`Matrix.det_vandermonde`); Legendre's formula ✓ (`Nat.Prime.multiplicity_factorial` etc.).

### Phase 1: analytic upper bound for interpolation determinants (the heart)
- 1.0 ✓ DONE 2026-12-04 (disc version, chosen instead of Bernstein ellipses for v1 because Mathlib has no
       Laurent-series theory; costs only constants): baker-lean/BakerLean/Laurent/DetSchwarz.lean
       `Laurent.norm_det_le`: φ_i entire, |φ_i| ≤ M_i on |w| ≤ R, |ζ_j| ≤ r ⇒
       |det(φ_i(ζ_j))| ≤ ν!·∏M_i·(r/R)^{ν(ν−1)/2}. Also `analyticOrderAt_det_ge` (order ≥ C(ν,2)) and
       `norm_le_of_le_analyticOrderAt` (Schwarz lemma of order C). Std axioms.
- 1.0b ✓ DONE 2026-12-04: BakerLean/Laurent/Analytic.lean `Laurent.norm_interpolationDet_le`:
       entries (r b₂+s b₁)^k exp(ℓ(rλ₁+sλ₂)) (complex logs allowed), |x_j| ≤ X ≤ ρ, ν·δ ≤ 1 with
       δ = Lmax·Smax·|Λ|/b₂ ⇒ |Δ| ≤ ν!·∏ ρ^{k_i} e^{ℓ_i|λ₁|ρ/b₂}·((X/ρ)^{C(ν,2)} + 2νδ).
       (Perturbation lemma `norm_det_mul_exp_sub_le`.) Points not centred (X = max x_j): costs a constant;
       centring x_j − Z is a later refinement. PHASE 1 (v1) COMPLETE.
       Old note — Next for Phase 1: the variant Laurent actually uses (points z_j real or in a disc, functions
       z^k e^{λz}), and the power-series-in-Λ expansion (Lombardo 4.14/4.21) or a direct substitute.
- 1.1 ~ Chebyshev polynomials ✓ (`Polynomial.Chebyshev.T`); need T_j((w+w⁻¹)/2) = (wʲ+w⁻ʲ)/2 ✗ (easy from cos identity).
- 1.2 ✗ Bernstein ellipse E_q := image of |w| = q under w ↦ (w+w⁻¹)/2; annulus q⁻¹ ≤ |w| ≤ q maps inside.
- 1.3 ✗ Lemma 3.3 (Chebyshev coefficients): |f| ≤ M on E_q ⇒ f = Σ a_j T_j on [−1,1], |a₀| ≤ M, |a_j| ≤ 2M q^{−j}.
       Proof: g(w) = f((w+w⁻¹)/2) Laurent series on annulus (Mathlib: Cauchy integral on circles ✓, Laurent series ~).
- 1.4 ✗ Prop 3.5 (determinant bound): x_j ∈ [−1,1], |g_i| ≤ M_i on E_q ⇒
       |det(g_i(x_j))| ≤ ν!·ν^{ν/2}·(2/(1−q⁻¹))^ν·q^{−C(ν,2)}·∏ M_i.   Uses 1.3, 0.1, 0.2, 0.4, limit n→∞.
- 1.5 ✗ Lemma 4.24 (row-block partition expansion) + Lemma 4.21 (bound per term) + 4.25, 4.27 ⇒ Prop 4.28:
       log|𝒟| ≤ log P_K + 2K + d_tot log Z − 3Σ log j! + d_tot log ρ₀ + max_{0≤m≤2K} B_m.
       (Power series in Λ of the determinant, eq. (46)–(47): needs summability of a multi-index series ~.)

### Phase 2: arithmetic lower bound (Liouville side)
- 2.1 ✓/~ house, heights, `Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr _)` (nonzero algebraic integer has |N| ≥ 1).
- 2.2 ✗ Denominator clearing: 𝒟 · (denominators)^{…} ∈ 𝓞 K; general-K version of Lombardo Lemma 4.10:
       log|𝒟| ≥ −(D−1)·(sum of conjugate bounds) − (height terms).  (Liouville inequality for a polynomial in α₁, α₂.)
       Mathlib: Height/NumberField ✓ helps; the GS/Baker fork has `exists_int_smul_isIntegral` and size bounds (AlgSize.lean).
- 2.3 ✗ (optional, improves constant) Prop 4.11/4.12: p-adic divisibility of the binomial determinant via Smith form.
       SKIP in v1.

### Phase 3: non-vanishing (zero lemma)
- 3.1 ✗ LMN Lemme 5 / Lombardo Thm 4.5: if #{α₁^r α₂^s : r<R₁, s<S₁} ≥ L and #{b₂r + b₁s : r<R₂, s<S₂} > (K−1)L,
       the KL × RS matrix (binom(b₂r+b₁s, k)·α₁^{ℓr}·α₂^{ℓs}) has rank KL.  Elementary but fiddly (polynomial in
       one variable times exponentials; induction). Need the statement from LMN 1995 / Laurent 2008 — get the PDF.
- 3.2 ✗ Counting lemmas: injectivity of (r,s) ↦ b₂r + b₁s for gcd/size conditions; multiplicative independence ⇒
       α₁^r α₂^s distinct.

### Phase 4: assembly
- 4.1 ✗ Main technical theorem: parameters + inequality (Phase-2 lower > Phase-1 upper) ⇒ contradiction unless
       |Λ| ≥ explicit bound.  (Lombardo §4.4, unread.)
- 4.2 ✗ Corollary: choose K, L, R, S, q's as functions of D, log A_i, b′; verify inequalities (real analysis, `nlinarith`,
       possibly `interval_cases`/norm_num on numeric constants).

## Reuse
- Mathlib: Vandermonde, Chebyshev, Cauchy integral, house/heights, norm ≥ 1, Stirling, Legendre.
- Karatarakis `baker` fork (Apache-2.0, verified locally in C:\ClaudeCode\Mathlib\mathlib-baker): AlgSize, Polydisc,
  SchwarzProduct, MultiIndex, AnalyticTsum may give multi-index series and size bookkeeping. Read before writing 1.5/2.2.
- Chudnovsky supplements (arXiv anc): interpolation-determinant machinery, but arXiv default license — check before
  copying; reading for ideas is fine.

## Size estimate (rough)
Phase 0 ~1.5k lines, Phase 1 ~4k, Phase 2 ~1.5k, Phase 3 ~2k, Phase 4 ~2k: ≈ 10k lines (cf. GS 11k).

## Suggested order
1. Phase 0.1 Cauchy–Binet and 0.2 Hadamard: standalone, immediately upstreamable to Mathlib, needed by everything.
2. Phase 1.2–1.4 (Prop 3.5): the new analytic lemma; independently publishable as a Mathlib file.
3. Get Laurent 2008 / LMN 1995 PDF (user) → pin the general statement of 3.1 and 4.1.
4. Phases 2, 3, 4.

## Open questions
- Exact general statement of Laurent 2008 Thm 1 / Cor 1 (need PDF).
- Whether Lombardo's corrected analytic lemma changes Laurent's constants (Lombardo claims stronger bounds possible).
- Lean version: build on upstream Mathlib (for upstreaming) — not on the baker fork.
