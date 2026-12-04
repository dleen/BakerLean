/-
Released under Apache 2.0 license.
-/
import BakerLean.Laurent.DetSchwarz

/-!
# The analytic upper bound for Laurent's interpolation determinant (disc version)

Let `λ₁, λ₂ ∈ ℂ` (logarithms of `α₁, α₂`), `b₁, b₂` positive integers and
`Λ = b₂ λ₂ - b₁ λ₁`. Laurent's interpolation matrix has rows indexed by pairs `(k, ℓ)` and columns
by pairs `(r, s)`, with entries
`(r b₂ + s b₁) ^ k · exp (ℓ (r λ₁ + s λ₂)) = (r b₂ + s b₁) ^ k · α₁ ^ (ℓ r) · α₂ ^ (ℓ s)`.

Writing `x = r b₂ + s b₁`, we have `r λ₁ + s λ₂ = (x λ₁ + s Λ) / b₂`, so the entry is
`φ_{k,ℓ}(x) · exp (ℓ s Λ / b₂)` with the entire function `φ_{k,ℓ}(w) = w ^ k exp (ℓ λ₁ w / b₂)`.
For `Λ = 0` the determinant is bounded by the Schwarz-type lemma `Laurent.norm_det_le`; for small
`Λ` we add a perturbation term (`Laurent.norm_det_mul_exp_sub_le`).

Main result: `Laurent.norm_interpolationDet_le`.
-/

open Finset Matrix Complex

namespace Laurent

variable {ν : ℕ}

/-- **Perturbation of a determinant by small exponential factors.** -/
theorem norm_det_mul_exp_sub_le (A E : Matrix (Fin ν) (Fin ν) ℂ) (M : Fin ν → ℝ) {δ : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ M i) (hE : ∀ i j, ‖E i j‖ ≤ δ) (hνδ : ν * δ ≤ 1) :
    ‖det (of fun i j => A i j * exp (E i j)) - det A‖ ≤
      ν.factorial * (∏ i, M i) * (2 * (ν * δ)) := by
  have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i i)
  rw [det_apply, det_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      ‖Equiv.Perm.sign σ • ∏ i, (of fun i j => A i j * exp (E i j)) (σ i) i -
        Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, M i) * (2 * (ν * δ)) := by
    intro σ
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    simp only [of_apply, prod_mul_distrib, ← Complex.exp_sum]
    rw [← mul_sub_one, norm_mul, norm_prod, ← Equiv.prod_comp σ M]
    have hsum : ‖∑ i, E (σ i) i‖ ≤ ν * δ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖E (σ i) i‖ ≤ ∑ _i : Fin ν, δ := sum_le_sum fun i _ => hE _ _
        _ = ν * δ := by simp
    exact mul_le_mul (prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hA _ _)
      ((norm_exp_sub_one_le (hsum.trans hνδ)).trans (by linarith)) (norm_nonneg _)
      (prod_nonneg fun i _ => hM _)
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm, mul_assoc]

/-- The entire functions of Laurent's construction. -/
noncomputable def phi (lam₁ : ℂ) (b₂ : ℕ) (k ℓ : ℕ) (w : ℂ) : ℂ :=
  w ^ k * exp (ℓ * lam₁ * w / b₂)

lemma differentiable_phi (lam₁ : ℂ) (b₂ k ℓ : ℕ) : Differentiable ℂ (phi lam₁ b₂ k ℓ) := by
  unfold phi; fun_prop

lemma norm_phi_le (lam₁ : ℂ) {b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ : ℕ) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖phi lam₁ b₂ k ℓ w‖ ≤ ρ ^ k * Real.exp (ℓ * ‖lam₁‖ * ρ / b₂) := by
  unfold phi
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hw
  rw [norm_mul, norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw k) ?_ (norm_nonneg _) (pow_nonneg hρ k)
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  gcongr

/-- Laurent's entries split as `φ_{k,ℓ}(r b₂ + s b₁) · exp (ℓ s Λ / b₂)`. -/
lemma entry_eq {lam₁ lam₂ : ℂ} {b₁ b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ r s : ℕ) :
    ((r * b₂ + s * b₁ : ℕ) : ℂ) ^ k * exp (ℓ * (r * lam₁ + s * lam₂)) =
      phi lam₁ b₂ k ℓ ((r * b₂ + s * b₁ : ℕ) : ℂ) *
        exp (ℓ * s * (b₂ * lam₂ - b₁ * lam₁) / b₂) := by
  unfold phi
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
  push_cast
  field_simp
  ring

/-- **Analytic upper bound** for Laurent's interpolation determinant (disc version).
Rows `i` carry `(k i, ℓ i)` and columns `j` carry `(r j, s j)`; `x_j = r_j b₂ + s_j b₁`.
If all `|x_j| ≤ X ≤ ρ` and `ν · (max ℓ) (max s) |Λ| / b₂ ≤ 1`, then
`|Δ| ≤ ν! ∏ M_i · ((X/ρ)^{ν(ν-1)/2} + 2 ν δ)`, where `M_i = ρ ^ k_i · exp (ℓ_i |λ₁| ρ / b₂)`. -/
theorem norm_interpolationDet_le (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (k ℓ r s : Fin ν → ℕ) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set δ := Lm * Sm * ‖Λ‖ / b₂
  set M : Fin ν → ℝ := fun i => ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => phi lam₁ b₂ (k i) (ℓ i)
    ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hA : ∀ i j, ‖A i j‖ ≤ M i := fun i j =>
    norm_phi_le lam₁ hb₂ _ _ ((hxn j).trans hXρ)
  have hE : ∀ i j, ‖E i j‖ ≤ δ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast, δ]
    have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) = of fun i j => A i j * exp (E i j) := by
    ext i j
    simp only [of_apply, A, E, Λ]
    rw [entry_eq hb₂]
  rw [hsplit]
  have h0 : ‖det A‖ ≤ ν.factorial * (∏ i, M i) * (X / ρ) ^ (ν * (ν - 1) / 2) :=
    norm_det_le (fun i => phi lam₁ b₂ (k i) (ℓ i)) (fun i => differentiable_phi _ _ _ _) _
      hX hXρ hxn M (fun i w hw => norm_phi_le lam₁ hb₂ _ _ hw)
  have h1 := norm_det_mul_exp_sub_le A E M hA hE hsmall
  calc ‖det (of fun i j => A i j * exp (E i j))‖
      ≤ ‖det (of fun i j => A i j * exp (E i j)) - det A‖ + ‖det A‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

end Laurent
