/-
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A Schwarz lemma for functions with small jets at many points

Extrapolation step of Baker's method. Let `f` be entire, let `ζ_1, …, ζ_S` be points at mutual
distance `≥ 2` with `‖ζ_i‖ ≤ ρ`, and assume the jets of `f` of order `< m` at every `ζ_i` are small:
`‖f^{(κ)}(ζ_i)‖ ≤ κ! ε`. Then `f` is small on a disc of radius `‖z‖ ≤ R`:

`‖f z‖ ≤ S m² ε (‖z‖+ρ)^N + ((‖z‖+ρ)/(R-ρ))^N (|f|_R + S m² ε (R+ρ)^N)`, `N = mS`
(`Multi.norm_le_of_small_jets`).

Proof. Hermite interpolation: `H = ∑_j Q_j P_j` with `Q_j = ∏_{i≠j} (z-ζ_i)^m` and `P_j` the
Taylor polynomial of degree `< m` at `ζ_j` of `T_j / Q_j`, where `T_j` is the Taylor polynomial of
`f` at `ζ_j`. Then `f - H` vanishes to order `m` at every `ζ_j` (`analyticOrderAt_sub_hermite`),
so the exact Schwarz lemma for several zeros (`norm_le_mul_norm_nodePoly`) applies to `f - H`.
The coefficients of `P_j` are bounded by Cauchy's estimate on the circle `‖z-ζ_j‖ = 1`, where
`‖Q_j‖ ≥ 1` and `‖T_j‖ ≤ m ε`.
-/

open Finset Metric Filter Topology

namespace Multi

/-! ### Exact Schwarz lemma with several zeros -/

/-- An entire function vanishing to order `m` at `ζ` is `(z - ζ)^m G(z)` with `G` entire. -/
lemma exists_eq_pow_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ζ : ℂ} {m : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt g ζ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, g z = (z - ζ) ^ m * G z := by
  obtain ⟨h, hh, hev⟩ := (natCast_le_analyticOrderAt (hg.analyticAt ζ)).mp hm
  classical
  set G : ℂ → ℂ := fun w => if w = ζ then h ζ else g w / (w - ζ) ^ m with hGdef
  have hGh : G =ᶠ[𝓝 ζ] h := by
    filter_upwards [hev] with w hw
    by_cases h0 : w = ζ
    · simp [G, h0]
    · have : (w - ζ) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h0)
      simp only [G, if_neg h0, hw, smul_eq_mul]
      field_simp
  have hG : Differentiable ℂ G := by
    intro w
    by_cases h0 : w = ζ
    · subst h0
      exact hh.differentiableAt.congr_of_eventuallyEq hGh
    · have : G =ᶠ[𝓝 w] fun v => g v / (v - ζ) ^ m := by
        filter_upwards [isOpen_ne.mem_nhds h0] with v hv
        simp [G, hv]
      exact ((hg w).div (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => (v - ζ) ^ m) w)
        (pow_ne_zero _ (sub_ne_zero.2 h0))).congr_of_eventuallyEq this
  refine ⟨G, hG, fun w => ?_⟩
  by_cases h0 : w = ζ
  · subst h0
    simpa [G, smul_eq_mul] using hev.self_of_nhds
  · have : (w - ζ) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h0)
    simp only [G, if_neg h0]
    field_simp

/-- `∏_{i ∈ s} (z - ζ_i)^m`. -/
noncomputable def nodePoly {ι : Type*} (ζ : ι → ℂ) (m : ℕ) (s : Finset ι) (z : ℂ) : ℂ :=
  ∏ i ∈ s, (z - ζ i) ^ m

lemma differentiable_nodePoly {ι : Type*} (ζ : ι → ℂ) (m : ℕ) (s : Finset ι) :
    Differentiable ℂ (nodePoly ζ m s) := by
  unfold nodePoly
  fun_prop

lemma nodePoly_ne_zero {ι : Type*} {ζ : ι → ℂ} {m : ℕ} {s : Finset ι} {z : ℂ}
    (h : ∀ i ∈ s, z ≠ ζ i) : nodePoly ζ m s z ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (sub_ne_zero.2 (h i hi))

lemma norm_nodePoly {ι : Type*} (ζ : ι → ℂ) (m : ℕ) (s : Finset ι) (z : ℂ) :
    ‖nodePoly ζ m s z‖ = ∏ i ∈ s, ‖z - ζ i‖ ^ m := by
  simp [nodePoly, norm_prod, norm_pow]

/-- Factoring out all the zeros: `g = Q · G` with `G` entire. -/
lemma exists_eq_nodePoly_mul {ι : Type*} [DecidableEq ι] {ζ : ι → ℂ}
    (hζ : Function.Injective ζ) {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) (s : Finset ι)
    (hm : ∀ i ∈ s, (m : ℕ∞) ≤ analyticOrderAt g (ζ i)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, g z = nodePoly ζ m s z * G z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, fun z => by simp [nodePoly]⟩
  | insert i s hi IH =>
    obtain ⟨G, hG, hgG⟩ := IH fun j hj => hm j (mem_insert_of_mem hj)
    have hord : (m : ℕ∞) ≤ analyticOrderAt G (ζ i) := by
      have h1 := hm i (mem_insert_self i s)
      have hgeq : g = nodePoly ζ m s * G := funext hgG
      rw [hgeq, analyticOrderAt_mul ((differentiable_nodePoly ζ m s).analyticAt _)
        (hG.analyticAt _)] at h1
      have hQ0 : analyticOrderAt (nodePoly ζ m s) (ζ i) = 0 := by
        refine analyticOrderAt_eq_zero.2 (Or.inr (nodePoly_ne_zero fun j hj h => ?_))
        exact hi (by rw [hζ h]; exact hj)
      rwa [hQ0, zero_add] at h1
    obtain ⟨G', hG', hGG'⟩ := exists_eq_pow_mul hG hord
    refine ⟨G', hG', fun z => ?_⟩
    rw [hgG z, hGG' z]
    simp only [nodePoly, prod_insert hi]
    ring

/-- **Schwarz lemma with several zeros**: if the entire function `g` vanishes to order `m` at
distinct points `ζ_i` and `‖g w‖ ≤ A ‖Q w‖` on the circle `‖w‖ = R` (where `Q ≠ 0`), then
`‖g z‖ ≤ A ‖Q z‖` for `‖z‖ ≤ R`. -/
theorem norm_le_mul_norm_nodePoly {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : ι → ℂ}
    (hζ : Function.Injective ζ) {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hm : ∀ i, (m : ℕ∞) ≤ analyticOrderAt g (ζ i)) {R A : ℝ} (hR : 0 < R)
    (hQR : ∀ w : ℂ, ‖w‖ = R → nodePoly ζ m univ w ≠ 0)
    (hA : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ A * ‖nodePoly ζ m univ w‖) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖g z‖ ≤ A * ‖nodePoly ζ m univ z‖ := by
  obtain ⟨G, hG, hgG⟩ := exists_eq_nodePoly_mul hζ hg univ fun i _ => hm i
  have hGb : ‖G z‖ ≤ A := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl
      (fun w hw => ?_) (by rw [closure_ball 0 hR.ne']; simpa using hz)
    rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hw
    have h1 := hA w hw
    rw [hgG w, norm_mul] at h1
    exact le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) (norm_pos_iff.2 (hQR w hw))
  rw [hgG z, norm_mul, mul_comm A]
  exact mul_le_mul_of_nonneg_left hGb (norm_nonneg _)

/-! ### Taylor expansion with an analytic remainder -/

/-- Taylor expansion at `ζ` with remainder `(z - ζ)^n F z`, `F` analytic at `ζ`. -/
lemma exists_taylor {φ : ℂ → ℂ} {ζ : ℂ} (hφ : AnalyticAt ℂ φ ζ) (n : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F ζ ∧ ∀ z, φ z =
      ∑ i ∈ range n, iteratedDeriv i φ ζ / i.factorial * (z - ζ) ^ i + (z - ζ) ^ n * F z := by
  have hψ : AnalyticAt ℂ (fun w => φ (w + ζ)) 0 := by
    have h1 : AnalyticAt ℂ φ ((fun w : ℂ => w + ζ) 0) := by simpa using hφ
    exact AnalyticAt.comp (f := fun w : ℂ => w + ζ) (x := 0) h1 (by fun_prop)
  obtain ⟨F0, hF0, hF0eq⟩ := hψ.exists_eq_sum_add_pow_mul n
  refine ⟨fun z => F0 (z - ζ), ?_, fun z => ?_⟩
  · have h1 : AnalyticAt ℂ F0 ((fun z : ℂ => z - ζ) ζ) := by simpa using hF0
    exact AnalyticAt.comp (f := fun z : ℂ => z - ζ) (x := ζ) h1 (by fun_prop)
  · have := hF0eq (z - ζ)
    simp only [sub_add_cancel] at this
    rw [this, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [iteratedDeriv_comp_add_const, zero_add, smul_eq_mul]
    ring

/-! ### Hermite interpolation -/

section Hermite

variable {S : ℕ} (ζ : Fin S → ℂ) (m : ℕ) (f : ℂ → ℂ)

/-- `Q_j = ∏_{i ≠ j} (z - ζ_i)^m`. -/
noncomputable abbrev Qex (j : Fin S) : ℂ → ℂ := nodePoly ζ m (univ.erase j)

/-- The Taylor polynomial of `f` at `ζ_j`, of degree `< m`. -/
noncomputable def taylorPoly (j : Fin S) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, iteratedDeriv k f (ζ j) / k.factorial * (z - ζ j) ^ k

/-- `T_j / Q_j`. -/
noncomputable def locFn (j : Fin S) (z : ℂ) : ℂ := taylorPoly ζ m f j z * (Qex ζ m j z)⁻¹

/-- `P_j`: the Taylor polynomial of `T_j / Q_j` at `ζ_j`, of degree `< m`. -/
noncomputable def hermPart (j : Fin S) (z : ℂ) : ℂ :=
  ∑ k ∈ range m, iteratedDeriv k (locFn ζ m f j) (ζ j) / k.factorial * (z - ζ j) ^ k

/-- The Hermite interpolant `H = ∑_j Q_j P_j`. -/
noncomputable def hermite (z : ℂ) : ℂ := ∑ j, Qex ζ m j z * hermPart ζ m f j z

lemma differentiable_taylorPoly (j : Fin S) : Differentiable ℂ (taylorPoly ζ m f j) := by
  unfold taylorPoly
  fun_prop

lemma differentiable_hermPart (j : Fin S) : Differentiable ℂ (hermPart ζ m f j) := by
  unfold hermPart
  fun_prop

lemma differentiable_hermite : Differentiable ℂ (hermite ζ m f) := by
  have := differentiable_nodePoly ζ m
  have := differentiable_hermPart ζ m f
  unfold hermite
  fun_prop

variable {ζ}

lemma Qex_ne_zero (hζ : Function.Injective ζ) (j : Fin S) : Qex ζ m j (ζ j) ≠ 0 :=
  nodePoly_ne_zero fun _ hi h => (ne_of_mem_erase hi) (hζ h).symm

/-- `f - H` vanishes to order `m` at every node. -/
theorem analyticOrderAt_sub_hermite (hζ : Function.Injective ζ) (hf : Differentiable ℂ f)
    (j : Fin S) : (m : ℕ∞) ≤ analyticOrderAt (fun z => f z - hermite ζ m f z) (ζ j) := by
  have hQ := differentiable_nodePoly ζ m (univ.erase j)
  have hQj := Qex_ne_zero m hζ j
  obtain ⟨F1, hF1, hF1eq⟩ := exists_taylor (hf.analyticAt (ζ j)) m
  have hloc : AnalyticAt ℂ (locFn ζ m f j) (ζ j) :=
    ((differentiable_taylorPoly ζ m f j).analyticAt _).mul ((hQ.analyticAt _).inv hQj)
  obtain ⟨F2, hF2, hF2eq⟩ := exists_taylor hloc m
  have hsplit : ∀ i ∈ univ.erase j, ∀ z,
      Qex ζ m i z = (z - ζ j) ^ m * nodePoly ζ m ((univ.erase i).erase j) z := by
    intro i hi z
    have hji : j ∈ univ.erase i := mem_erase.2 ⟨(ne_of_mem_erase hi).symm, mem_univ j⟩
    exact (mul_prod_erase (univ.erase i) (fun k => (z - ζ k) ^ m) hji).symm
  have hH := differentiable_hermite ζ m f
  have hdiff : Differentiable ℂ (fun z => f z - hermite ζ m f z) := by fun_prop
  rw [natCast_le_analyticOrderAt (hdiff.analyticAt _)]
  refine ⟨fun z => F1 z + Qex ζ m j z * F2 z -
      ∑ i ∈ univ.erase j, nodePoly ζ m ((univ.erase i).erase j) z * hermPart ζ m f i z,
    ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun z => ∑ i ∈ univ.erase j,
        nodePoly ζ m ((univ.erase i).erase j) z * hermPart ζ m f i z) (ζ j) :=
      (Differentiable.fun_sum fun i _ => (differentiable_nodePoly ζ m _).mul
        (differentiable_hermPart ζ m f i)).analyticAt _
    exact (hF1.add ((hQ.analyticAt _).mul hF2)).sub h1
  · filter_upwards [hQ.continuous.continuousAt.eventually_ne hQj] with z hz
    have hP : Qex ζ m j z * hermPart ζ m f j z =
        taylorPoly ζ m f j z - Qex ζ m j z * ((z - ζ j) ^ m * F2 z) := by
      have h2 := hF2eq z
      rw [← hermPart] at h2
      have h3 : hermPart ζ m f j z = locFn ζ m f j z - (z - ζ j) ^ m * F2 z := by
        rw [h2]; ring
      rw [h3, locFn]
      field_simp
    have hH : hermite ζ m f z = Qex ζ m j z * hermPart ζ m f j z +
        (z - ζ j) ^ m * ∑ i ∈ univ.erase j,
          nodePoly ζ m ((univ.erase i).erase j) z * hermPart ζ m f i z := by
      rw [hermite, ← add_sum_erase _ _ (mem_univ j), mul_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [hsplit i hi z]
      ring
    rw [hH, hP, hF1eq z, ← taylorPoly, smul_eq_mul]
    ring

end Hermite

/-! ### Bounds and the approximate Schwarz lemma -/

section Bounds

variable {S : ℕ} {ζ : Fin S → ℂ} {m : ℕ} {f : ℂ → ℂ}

/-- Near a node, `‖Q_j‖ ≥ 1` when the nodes are `2`-separated. -/
lemma one_le_norm_Qex (hsep : ∀ i j, i ≠ j → 2 ≤ ‖ζ i - ζ j‖) (j : Fin S) {z : ℂ}
    (hz : ‖z - ζ j‖ ≤ 1) : 1 ≤ ‖Qex ζ m j z‖ := by
  rw [Qex, norm_nodePoly]
  calc (1 : ℝ) = ∏ _i ∈ univ.erase j, (1 : ℝ) := prod_const_one.symm
    _ ≤ ∏ i ∈ univ.erase j, ‖z - ζ i‖ ^ m := by
      refine prod_le_prod (fun _ _ => zero_le_one) fun i hi => one_le_pow₀ ?_
      have h1 := hsep j i (ne_of_mem_erase hi).symm
      have h2 : ‖ζ j - ζ i‖ ≤ ‖z - ζ i‖ + ‖z - ζ j‖ := by
        calc ‖ζ j - ζ i‖ = ‖(z - ζ i) - (z - ζ j)‖ := by congr 1; ring
          _ ≤ ‖z - ζ i‖ + ‖z - ζ j‖ := norm_sub_le _ _
      linarith

/-- Cauchy's estimate for the coefficients of `P_j`. -/
lemma norm_iteratedDeriv_locFn_le (hsep : ∀ i j, i ≠ j → 2 ≤ ‖ζ i - ζ j‖) {j : Fin S}
    {ε : ℝ} (hε : 0 ≤ ε) (hjet : ∀ κ < m, ‖iteratedDeriv κ f (ζ j)‖ ≤ κ.factorial * ε)
    (k : ℕ) : ‖iteratedDeriv k (locFn ζ m f j) (ζ j)‖ ≤ k.factorial * (m * ε) := by
  have hdiff : DifferentiableOn ℂ (locFn ζ m f j) (closedBall (ζ j) 1) := by
    intro z hz
    have hQz : Qex ζ m j z ≠ 0 := by
      have := one_le_norm_Qex (m := m) hsep j (by rwa [mem_closedBall, dist_eq_norm] at hz)
      exact norm_pos_iff.1 (by linarith)
    exact ((differentiable_taylorPoly ζ m f j z).mul
      ((differentiable_nodePoly ζ m _ z).inv hQz)).differentiableWithinAt
  have hdcl : DiffContOnCl ℂ (locFn ζ m f j) (ball (ζ j) 1) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  have hC : ∀ z ∈ sphere (ζ j) 1, ‖locFn ζ m f j z‖ ≤ m * ε := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [locFn, norm_mul, norm_inv]
    have hQ1 := one_le_norm_Qex (m := m) hsep j hz.le
    have hT : ‖taylorPoly ζ m f j z‖ ≤ m * ε := by
      unfold taylorPoly
      calc ‖∑ k ∈ range m, iteratedDeriv k f (ζ j) / k.factorial * (z - ζ j) ^ k‖
          ≤ ∑ k ∈ range m, ‖iteratedDeriv k f (ζ j) / k.factorial * (z - ζ j) ^ k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range m, ε := sum_le_sum fun k hk => by
            rw [norm_mul, norm_div, norm_pow, hz, one_pow, mul_one, Complex.norm_natCast,
              div_le_iff₀ (by positivity)]
            linarith [hjet k (mem_range.1 hk)]
        _ = m * ε := by rw [sum_const, card_range, nsmul_eq_mul]
    calc ‖taylorPoly ζ m f j z‖ * ‖Qex ζ m j z‖⁻¹ ≤ (m * ε) * 1 :=
          mul_le_mul hT (inv_le_one_of_one_le₀ hQ1) (by positivity) (by positivity)
      _ = m * ε := mul_one _
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdcl hC

lemma norm_hermPart_le (hsep : ∀ i j, i ≠ j → 2 ≤ ‖ζ i - ζ j‖) {j : Fin S}
    {ε : ℝ} (hε : 0 ≤ ε) (hjet : ∀ κ < m, ‖iteratedDeriv κ f (ζ j)‖ ≤ κ.factorial * ε)
    {z : ℂ} {D : ℝ} (hD1 : 1 ≤ D) (hzD : ‖z - ζ j‖ ≤ D) :
    ‖hermPart ζ m f j z‖ ≤ m ^ 2 * ε * D ^ m := by
  unfold hermPart
  calc ‖∑ k ∈ range m, iteratedDeriv k (locFn ζ m f j) (ζ j) / k.factorial * (z - ζ j) ^ k‖
      ≤ ∑ k ∈ range m,
          ‖iteratedDeriv k (locFn ζ m f j) (ζ j) / k.factorial * (z - ζ j) ^ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ range m, m * ε * D ^ m := sum_le_sum fun k hk => by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have h1 := norm_iteratedDeriv_locFn_le hsep hε hjet k
        have h2 : ‖iteratedDeriv k (locFn ζ m f j) (ζ j)‖ / k.factorial ≤ m * ε := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h3 : ‖z - ζ j‖ ^ k ≤ D ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) hzD k).trans
            (pow_le_pow_right₀ hD1 (mem_range.1 hk).le)
        exact mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = m ^ 2 * ε * D ^ m := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma norm_hermite_le (hsep : ∀ i j, i ≠ j → 2 ≤ ‖ζ i - ζ j‖) {ε : ℝ} (hε : 0 ≤ ε)
    (hjet : ∀ i, ∀ κ < m, ‖iteratedDeriv κ f (ζ i)‖ ≤ κ.factorial * ε)
    {z : ℂ} {D : ℝ} (hD1 : 1 ≤ D) (hzD : ∀ i, ‖z - ζ i‖ ≤ D) :
    ‖hermite ζ m f z‖ ≤ S * m ^ 2 * ε * D ^ (m * S) := by
  unfold hermite
  calc ‖∑ j, Qex ζ m j z * hermPart ζ m f j z‖ ≤ ∑ j, ‖Qex ζ m j z * hermPart ζ m f j z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin S, m ^ 2 * ε * D ^ (m * S) := sum_le_sum fun j _ => by
        rw [norm_mul]
        have hQ : ‖Qex ζ m j z‖ ≤ D ^ (m * (S - 1)) := by
          rw [Qex, norm_nodePoly]
          calc ∏ i ∈ univ.erase j, ‖z - ζ i‖ ^ m ≤ ∏ _i ∈ univ.erase j, D ^ m :=
                prod_le_prod (fun _ _ => by positivity) fun i _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (hzD i) m
            _ = D ^ (m * (S - 1)) := by
                rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
                  ← pow_mul]
        have hP := norm_hermPart_le hsep hε (hjet j) hD1 (hzD j)
        have hS : m * (S - 1) + m = m * S := by
          have := Fin.pos j
          rw [← mul_add_one]
          congr 1
          omega
        calc ‖Qex ζ m j z‖ * ‖hermPart ζ m f j z‖ ≤ D ^ (m * (S - 1)) * (m ^ 2 * ε * D ^ m) :=
              mul_le_mul hQ hP (norm_nonneg _) (by positivity)
          _ = m ^ 2 * ε * D ^ (m * S) := by rw [← hS, pow_add]; ring
    _ = S * m ^ 2 * ε * D ^ (m * S) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Approximate Schwarz lemma** (small jets at `2`-separated nodes `‖ζ_i‖ ≤ ρ`). -/
theorem norm_le_of_small_jets (hsep : ∀ i j, i ≠ j → 2 ≤ ‖ζ i - ζ j‖)
    (hf : Differentiable ℂ f) {ε : ℝ} (hε : 0 ≤ ε)
    (hjet : ∀ i, ∀ κ < m, ‖iteratedDeriv κ f (ζ i)‖ ≤ κ.factorial * ε)
    {ρ R F : ℝ} (hρ : ∀ i, ‖ζ i‖ ≤ ρ) (hρR : ρ < R) (hR1 : 1 ≤ R + ρ)
    (hF : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ F) {z : ℂ} (hz : ‖z‖ ≤ R) (hz1 : 1 ≤ ‖z‖ + ρ) :
    ‖f z‖ ≤ S * m ^ 2 * ε * (‖z‖ + ρ) ^ (m * S) +
      ((‖z‖ + ρ) / (R - ρ)) ^ (m * S) * (F + S * m ^ 2 * ε * (R + ρ) ^ (m * S)) := by
  classical
  have hζ : Function.Injective ζ := fun i j h => by
    by_contra hij
    have := hsep i j hij
    rw [h, sub_self, norm_zero] at this
    norm_num at this
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hRρ : 0 < R - ρ := by linarith
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF R (by simp [hR.le]))
  have hH := differentiable_hermite ζ m f
  have hg : Differentiable ℂ (fun w => f w - hermite ζ m f w) := by fun_prop
  have hord := fun i => analyticOrderAt_sub_hermite m f hζ hf i
  have hdist : ∀ w : ℂ, ∀ i, ‖w - ζ i‖ ≤ ‖w‖ + ρ := fun w i =>
    (norm_sub_le _ _).trans (by linarith [hρ i])
  have hdistR : ∀ w : ℂ, ‖w‖ = R → ∀ i, R - ρ ≤ ‖w - ζ i‖ := fun w hw i => by
    have := norm_sub_norm_le w (ζ i)
    linarith [hρ i]
  have hQlow : ∀ w : ℂ, ‖w‖ = R → (R - ρ) ^ (m * S) ≤ ‖nodePoly ζ m univ w‖ := by
    intro w hw
    rw [norm_nodePoly]
    calc (R - ρ) ^ (m * S) = ∏ _i : Fin S, (R - ρ) ^ m := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ ∏ i : Fin S, ‖w - ζ i‖ ^ m :=
          prod_le_prod (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_left₀ hRρ.le (hdistR w hw i) m
  have hQup : ‖nodePoly ζ m univ z‖ ≤ (‖z‖ + ρ) ^ (m * S) := by
    rw [norm_nodePoly]
    calc ∏ i : Fin S, ‖z - ζ i‖ ^ m ≤ ∏ _i : Fin S, (‖z‖ + ρ) ^ m :=
          prod_le_prod (fun _ _ => by positivity) fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hdist z i) m
      _ = (‖z‖ + ρ) ^ (m * S) := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  set B := F + S * m ^ 2 * ε * (R + ρ) ^ (m * S) with hBdef
  have hB : 0 ≤ B := by positivity
  have hgR : ∀ w : ℂ, ‖w‖ = R →
      ‖f w - hermite ζ m f w‖ ≤ B / (R - ρ) ^ (m * S) * ‖nodePoly ζ m univ w‖ := by
    intro w hw
    have h1 : ‖f w - hermite ζ m f w‖ ≤ B :=
      (norm_sub_le _ _).trans (add_le_add (hF w hw)
        (norm_hermite_le hsep hε hjet hR1 fun i => by rw [← hw]; exact hdist w i))
    calc ‖f w - hermite ζ m f w‖ ≤ B := h1
      _ = B / (R - ρ) ^ (m * S) * (R - ρ) ^ (m * S) := by field_simp
      _ ≤ B / (R - ρ) ^ (m * S) * ‖nodePoly ζ m univ w‖ :=
          mul_le_mul_of_nonneg_left (hQlow w hw) (div_nonneg hB (by positivity))
  have hQne : ∀ w : ℂ, ‖w‖ = R → nodePoly ζ m univ w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hQlow w hw))
  have hgz := norm_le_mul_norm_nodePoly hζ hg hord hR hQne hgR hz
  calc ‖f z‖ = ‖hermite ζ m f z + (f z - hermite ζ m f z)‖ := by congr 1; ring
    _ ≤ ‖hermite ζ m f z‖ + ‖f z - hermite ζ m f z‖ := norm_add_le _ _
    _ ≤ S * m ^ 2 * ε * (‖z‖ + ρ) ^ (m * S) + B / (R - ρ) ^ (m * S) * (‖z‖ + ρ) ^ (m * S) :=
        add_le_add (norm_hermite_le hsep hε hjet hz1 (hdist z))
          (hgz.trans (mul_le_mul_of_nonneg_left hQup (div_nonneg hB (by positivity))))
    _ = _ := by rw [div_pow]; ring

end Bounds

end Multi
