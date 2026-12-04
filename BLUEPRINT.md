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
- 2.2 ✓ DONE 2026-12-04 (trivial-combinatorics version, no Lemme 4): BakerLean/Laurent/Liouville.lean
       `Laurent.one_le_of_place_bounds` (product formula ⇒ Liouville, via Mathlib `prod_abs_eq_one`, `mulHeight₁`),
       `Laurent.one_le_det_liouville`: A i j = z i j · γ₁^{e₁ i j} γ₂^{e₂ i j}, z ∈ ℤ, e_t i j ≤ E_t j, det A ≠ 0 ⇒
       1 ≤ w₀(det A)^{m₀} · (∏ᵢ √∑ⱼ zᵢⱼ²)^{D−m₀} · H(γ₁)^{∑E₁} · H(γ₂)^{∑E₂}  (H = mulHeight₁, log H = D·h).
       Also `Matrix.norm_det_le_of_le_mul` (Hadamard with column weights, Hadamard.lean). Std axioms.
       Remaining for Lemme 6: bound ∏ᵢ √∑ⱼ C(n_j,k_i)² (binomials ≤ b^k-type bound), centring (optional).
- 2.2-old ✗ Denominator clearing: 𝒟 · (denominators)^{…} ∈ 𝓞 K; general-K version of Lombardo Lemma 4.10:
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
- 4.1 ✓ DONE 2026-12-04 (crude, disc analytic bound + trivial combinatorics): BakerLean/Laurent/Main.lean
       `main_inequality` and `linearForm_lower_bound`: if (2C₀a)^{m₀}·A^{D−m₀}·H(α₁)^{(L−1)(R−1)KL}·H(α₂)^{(L−1)(S−1)KL} < 1
       with a = (X/ρ)^{C(KL,2)}, C₀ = (KL)!∏(ρ+k)^k/k!·e^{ℓ|λ₁|ρ/b₂}, A = ∏√(KL)X^k/k!, X ≥ (R−1)b₂+(S−1)b₁,
       then KL(L−1)(S−1)|Λ|/b₂ > min(a/2, 1). Also Analytic.lean `norm_binomialInterpolationDet_le`.
- 4.1b ✓ DONE 2026-12-04 REFINED (Laurent's shape): DetSchwarzConst.lean (Schwarz lemma with constant columns,
       `norm_det_mul_exp_le_refined`: 2δ ≤ (r/R)^ν ⇒ |det(φ_i(ζ_j)e^{E_ij})| ≤ 2^ν ν!∏M (r/R)^{C(ν,2)}),
       Refined.lean `linearForm_lower_bound_refined`: if (2^ν C₀ a)^{m₀}·A^{D−m₀}·H₁^{…}·H₂^{…} < 1 then
       (L−1)(S−1)|Λ|/b₂ > min((X/ρ)^ν/2, 1).  The crude 4.1 only gives |Λ| ≳ (X/ρ)^{ν²/2} (useless shape).
       Feasibility (scripts/feas2.py, D=1, α=2,3, b₁=b₂=b): hparam satisfiable, −log|Λ| ≤ C (log b)² log2 log3 with
       C ≈ 620–710 for b = 10³…10¹² (Laurent: 25.2). Shape confirmed.
- 4.1-old ✗ Main technical theorem: parameters + inequality (Phase-2 lower > Phase-1 upper) ⇒ contradiction unless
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

## Laurent 2008 read (papers/aa133-4-03.pdf, text in papers/aa133-4-03.txt), 2026-12-04
- Thm 1 (general, params K≥2, L, R1,R2,S1,S2, ϱ>1, 1/3≤µ≤1): if (1) Card{α1^r α2^s: r<R1,s<S1} ≥ L and
  Card{r b2+s b1: r<R2,s<S2} > (K−1)L, and (2) K(σL−1)logϱ − (D+1)log N − D(K−1)log b − gL(R a1+S a2) > ε(N),
  then |Λ'| > ϱ^{−µKL}. N=KL, R=R1+R2−1, S=S1+S2−1, g=1/4−N/(12RS), σ=(1+2µ−µ²)/2,
  b=((R−1)b2+(S−1)b1)/2·(∏_{k<K} k!)^{−2/(K²−K)}, a_i ≥ ϱ|log α_i| − log|α_i| + 2D h(α_i), D=[Q(α):Q]/[R(α):R].
- Matrix: entries C(r b2+s b1, k)·α1^{ℓr}α2^{ℓs} (BINOMIAL, needed for integrality); rows (k,ℓ), cols (r,s).
- Rank (stage 3) = [LMN 1995, Lemme 5]; arithmetic lower bound (stage 2, Lemma 1 here) = [LMN 1995, Lemme 6].
  BOTH ARE ONLY CITED in Laurent 2008 → LMN 1995 (J. Number Theory 55, 285–321) is still needed.
- Analytic part (Lemma 2–4) is self-contained here: centring η, λ_i = ℓ_i − (L−1)/2, expansion of e^{λ_i s_j Λ/b2}
  in power series, Schwarz on each Δ_n (multiplicity Σ C(ν_k,2)), combinatorial Lemma 3. Our Analytic.lean is the
  µ=1-type crude version (first-order perturbation); Laurent's Lemma 2 is the refinement for better constants.
- Thm 2 / Cor 1-2: parameter choice (L in (8), k root of UX²−VX−W, K=1+⌊kLa1a2⌋, R_i,S_i as √ formulas),
  Liouville inequality for the small-b'' case (Waldschmidt Exercise 3.7.b). Cor 1: log|Λ| ≥ −C1 D⁴ (max{log b'+0.21, m/D, 1})² log A1 log A2.

## LMN 1995 read (papers/Formes-lin-aires-...pdf, scanned; page images in papers/lmn/pNN.png), 2026-12-04
STAGE 3 (non-vanishing) — ✓ DONE 2026-12-04 in BakerLean/Laurent/ZeroLemma.lean (exists_det_pow_ne_zero, zero_lemma,
  rows_independent; std axioms; hypotheses α₁, α₂ ≠ 0; Lemme 1 proved via 'nonzero poly of degree < L has < L roots').
  ✓ DONE 2026-12-04 (BakerLean/Laurent/Minor.lean): `laurentMatrix` (rows (k,ℓ) : Fin K × Fin L, cols (r,s)),
  `laurentMatrix_rows_independent`, `Matrix.exists_det_submatrix_ne_zero`, `exists_laurent_minor_ne_zero`.
  Arithmetic.lean `one_le_laurent_minor`: Liouville bound for that nonzero minor over a number field.
  Original notes (pp. 290–291, 296):
- Lemme 1: 0 ≤ K₁ < … < K_n < L, set 𝓔 ⊂ ℂ with ≥ L points ⇒ ∃ a₁..a_n ∈ 𝓔 with det(a_j^{K_i}) ≠ 0.
  (Induction on n; P(z) = det(...z^{K_i}) = A z^{K_n} + … has the n−1 chosen points as roots, deg Q = K_n−(n−1) < L−(n−1).)
- Prop 1 (Nesterenko zero lemma): K, L, R1,R2,S1,S2 ≥ 1, R=R1+R2−1, S=S1+S2−1, β ∈ ℂ. If
  (3.1) Card{α1^r α2^s : r<R1, s<S1} ≥ L and (3.2) Card{r+sβ : r<R2, s<S2} > (K−1)L, then for every nonzero
  P ∈ ℂ[X,Y] with deg_X ≤ K−1, deg_Y ≤ L−1, some P(r+sβ, α1^r α2^s) (r<R, s<S) is ≠ 0.
  Proof: P = Σ Q_i(X) Y^{K_i}; Lemme 1 picks 𝓛 ⊂ {(r,s): r<R1,s<S1}, |𝓛|=n, B = det((α1^rα2^s)^{K_i}) ≠ 0;
  Δ(X) = det(Q_i(X+r+sβ)(α1^rα2^s)^{K_i}) has leading coeff b₁…b_n B ≠ 0, degree Σ m_i ≤ n(K−1) ≤ (K−1)L;
  Cramer: Y^{K_i}Δ(X) = Σ P_{r,s}(X,Y) S_{r,s}(X) ⇒ Δ(r0+s0β) = 0 for r0<R2, s0<S2 ⇒ too many roots.
- Lemme 5: under (1) the KL×RS matrix (C(rb2+sb1,k) α1^{ℓr} α2^{ℓs}) has rank KL (rows dependent ⇒ such P vanishes).
  (Uses β = b1/b2 after scaling X; binomials span polynomials of degree < K.)
STAGE 2 (arithmetic lower bound) — Lemme 6 (pp. 297–299):
- log|Δ| ≥ −(D−1)/2·N log N + (M1+G1)log|α1| + (M2+G2)log|α2| − 2DG1 h(α1) − 2DG2 h(α2) − ½(D−1)(K−1)N log b,
  g = 1/4 − N/(12RS), G1 = gLRN/2, G2 = gLSN/2, M1 = (L−1)Σr_j/2, M2 = (L−1)Σs_j/2.
- Ingredients: P(X,Y) = Σ_σ sg(σ) ∏ C(r_{σ(i)}b2+s_{σ(i)}b1, k_i) X^{Σ ℓ_i r_σ(i)} Y^{Σ ℓ_i s_σ(i)}, Δ = P(α1,α2);
  sup-norm |P| on the torus ≤ N^{N/2} b^{(K−1)N/2} via Hadamard (our Hadamard.lean!) after centring η;
  Lemme 4 (combinatorial: M − G ≤ Σ ℓ_ν r_ν ≤ M + G, uses Lemme 2, 3 and Lemma 3 of Laurent 1994 [2]);
  Liouville inequality |Q(γ1,γ2)| ≥ |Q|^{−(D−1)} max(1,|γ1|)^{d1}… exp(−D(d1 h(γ1)+d2 h(γ2))) (Waldschmidt book
  ch. 3 ex. 1–4; product formula). This Liouville inequality is the main missing Mathlib piece for stage 2.
- Simplification option for v1: Lemme 4 only improves constants (G vs trivial bound LRN/2·…): could use the trivial
  bound |Σ ℓ r − M| ≤ (L−1)(R−1)N/2 first.
