/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Descent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The auxiliary exponential polynomials

For `v ∈ ℝ^d` put `θ_t = ∑_k p_{t,k} v_k` and `g_σ(z) = ∑_t c_t p_t^σ exp(θ_t z)` (entire).

* `Multi.iteratedDeriv_gfun`: `g_σ^{(κ)}(z) = ∑_t c_t p_t^σ θ_t^κ exp(θ_t z)`.
* `Multi.sum_theta_pow_eq_zero`: if `Van K S` holds and `exp ℓ_j = α_j`, then at every odd node
  `s < 2S` and for `|σ| + κ < K`, `∑_t c_t p_t^σ θ_t^κ exp(s ⟨t,ℓ⟩) = 0` (substitute
  `Φ = Y^σ (∑_k v_k Y_k)^κ` in the vanishing equations).
* `Multi.norm_iteratedDeriv_gfun_le`: hence the jets of `g_σ` at the nodes are small:
  `‖g_σ^{(κ)}(s)‖ ≤ κ! ∑_t |c_t| |p_t^σ| e^{|θ_t|} |exp(θ_t s) - exp(s⟨t,ℓ⟩)|`.
-/

open Finset

namespace Multi

variable {n d : ℕ}

/-- Monomial vanishing gives vanishing for every polynomial of smaller total degree (any
commutative ring of coefficients). -/
lemma sum_eval_eq_zero' {R : Type*} [CommRing R] (A : Matrix (Fin d) (Fin n) ℤ)
    (c : (Fin n → ℕ) → ℤ) {F : Finset (Fin n → ℕ)} {w : (Fin n → ℕ) → R} {K : ℕ}
    (h : ∀ σ : Fin d → ℕ, ∑ k, σ k < K → ∑ t ∈ F, (c t : R) * (pmon A t σ : R) * w t = 0)
    (Φ : MvPolynomial (Fin d) R) (hΦ : Φ.totalDegree < K) :
    ∑ t ∈ F, (c t : R) * MvPolynomial.eval (fun k => (pvec A t k : R)) Φ * w t = 0 := by
  simp_rw [MvPolynomial.eval_eq', mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  have hdeg : ∑ k, e k < K := by
    have := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  have := h e hdeg
  calc ∑ t ∈ F, (c t : R) * (Φ.coeff e * ∏ k, (pvec A t k : R) ^ e k) * w t
      = Φ.coeff e * ∑ t ∈ F, (c t : R) * (pmon A t e : R) * w t := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        simp only [pmon]
        push_cast
        ring
    _ = 0 := by rw [this, mul_zero]

/-- `θ_t = ∑_k p_{t,k} v_k`. -/
def theta (A : Matrix (Fin d) (Fin n) ℤ) (v : Fin d → ℝ) (t : Fin n → ℕ) : ℝ :=
  ∑ k, (pvec A t k : ℝ) * v k

/-- `Y^σ (∑_k v_k Y_k)^κ`. -/
noncomputable def derivPoly (v : Fin d → ℝ) (σ : Fin d → ℕ) (κ : ℕ) : MvPolynomial (Fin d) ℝ :=
  (∏ k, MvPolynomial.X k ^ σ k) * (∑ k, MvPolynomial.C (v k) * MvPolynomial.X k) ^ κ

lemma totalDegree_derivPoly (v : Fin d → ℝ) (σ : Fin d → ℕ) (κ : ℕ) :
    (derivPoly v σ κ).totalDegree ≤ ∑ k, σ k + κ := by
  unfold derivPoly
  refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun k _ => ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, mul_one]
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 : (∑ k, MvPolynomial.C (v k) * MvPolynomial.X k :
        MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    calc κ * _ ≤ κ * 1 := Nat.mul_le_mul_left _ h1
      _ = κ := mul_one _

lemma eval_derivPoly (v : Fin d → ℝ) (σ : Fin d → ℕ) (κ : ℕ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (derivPoly v σ κ) = (∏ k, y k ^ σ k) * (∑ k, v k * y k) ^ κ := by
  simp [derivPoly, map_prod, map_sum]

variable (A : Matrix (Fin d) (Fin n) ℤ) (T : Fin n → ℕ) (c : (Fin n → ℕ) → ℤ) (v : Fin d → ℝ)

/-- `g_σ(z) = ∑_t c_t p_t^σ exp(θ_t z)`. -/
noncomputable def gfun (σ : Fin d → ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ box T, (c t : ℂ) * (pmon A t σ : ℂ) * Complex.exp (theta A v t * z)

lemma differentiable_gfun (σ : Fin d → ℕ) : Differentiable ℂ (gfun A T c v σ) := by
  unfold gfun
  fun_prop

lemma iteratedDeriv_gfun (σ : Fin d → ℕ) (κ : ℕ) (z : ℂ) :
    iteratedDeriv κ (gfun A T c v σ) z = ∑ t ∈ box T,
      (c t : ℂ) * (pmon A t σ : ℂ) * (theta A v t : ℂ) ^ κ * Complex.exp (theta A v t * z) := by
  unfold gfun
  rw [iteratedDeriv_fun_sum fun t _ => by fun_prop]
  refine sum_congr rfl fun t _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  ring

variable {A T c}

/-- `∏_j α_j^{t_j s} = exp(s ⟨t, ℓ⟩)` when `exp ℓ_j = α_j`. -/
lemma prod_pow_eq_exp {α : Fin n → ℚ} {ℓ : Fin n → ℝ} (hℓ : ∀ j, Real.exp (ℓ j) = α j)
    (t : Fin n → ℕ) (s : ℕ) :
    ∏ j, (α j : ℝ) ^ (t j * s) = Real.exp (s * ∑ j, (t j : ℝ) * ℓ j) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [← hℓ j, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The exact equations behind the small jets. -/
theorem sum_theta_pow_eq_zero {α : Fin n → ℚ} {ℓ : Fin n → ℝ} (hℓ : ∀ j, Real.exp (ℓ j) = α j)
    {K S : ℕ} (hV : Van A α T c K S) {σ : Fin d → ℕ} {κ : ℕ} (hσκ : ∑ k, σ k + κ < K)
    {u : ℕ} (hu : u < S) :
    ∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * theta A v t ^ κ *
      Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j) = 0 := by
  have h : ∀ σ' : Fin d → ℕ, ∑ k, σ' k < K → ∑ t ∈ box T, (c t : ℝ) * (pmon A t σ' : ℝ) *
      Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j) = 0 := by
    intro σ' hσ'
    have := hV σ' hσ' u hu
    rw [Gint] at this
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) this
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Rat.cast_pow, Rat.cast_intCast,
      Rat.cast_zero] at h2
    rw [← h2]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_pow_eq_exp hℓ]
  have := sum_eval_eq_zero' A c h (derivPoly v σ κ)
    ((totalDegree_derivPoly v σ κ).trans_lt hσκ)
  rw [← this]
  refine sum_congr rfl fun t _ => ?_
  have hth : theta A v t = ∑ k, v k * (pvec A t k : ℝ) :=
    sum_congr rfl fun k _ => mul_comm _ _
  have hpm : (pmon A t σ : ℝ) = ∏ k, (pvec A t k : ℝ) ^ σ k := by
    simp only [pmon]
    push_cast
    rfl
  rw [eval_derivPoly, hth, hpm]
  ring

/-- **Small jets at the nodes.** -/
theorem norm_iteratedDeriv_gfun_le {α : Fin n → ℚ} {ℓ : Fin n → ℝ}
    (hℓ : ∀ j, Real.exp (ℓ j) = α j) {K S : ℕ} (hV : Van A α T c K S) {σ : Fin d → ℕ} {κ : ℕ}
    (hσκ : ∑ k, σ k + κ < K) {u : ℕ} (hu : u < S) :
    ‖iteratedDeriv κ (gfun A T c v σ) ((2 * u + 1 : ℕ) : ℂ)‖ ≤ κ.factorial *
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| * Real.exp |theta A v t| *
        |Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j)| := by
  have h0 := sum_theta_pow_eq_zero v hℓ hV hσκ hu
  have hreal : iteratedDeriv κ (gfun A T c v σ) ((2 * u + 1 : ℕ) : ℂ) =
      ((∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * theta A v t ^ κ *
        (Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j)) : ℝ) : ℂ) := by
    rw [iteratedDeriv_gfun]
    have : ∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * theta A v t ^ κ *
        (Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j)) =
        ∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * theta A v t ^ κ *
          Real.exp (theta A v t * (2 * u + 1 : ℕ)) := by
      rw [← sub_zero (∑ t ∈ box T, _ * Real.exp (theta A v t * (2 * u + 1 : ℕ))), ← h0,
        ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      ring
    rw [this]
    push_cast
    rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have hfact : |theta A v t| ^ κ ≤ κ.factorial * Real.exp |theta A v t| := by
    have := Real.pow_div_factorial_le_exp _ (abs_nonneg (theta A v t)) κ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h1 : 0 ≤ |(c t : ℝ)| * |(pmon A t σ : ℝ)| := by positivity
  calc |(c t : ℝ)| * |(pmon A t σ : ℝ)| * |theta A v t| ^ κ *
        |Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j)|
      ≤ |(c t : ℝ)| * |(pmon A t σ : ℝ)| * (κ.factorial * Real.exp |theta A v t|) *
        |Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * ℓ j)| := by gcongr
    _ = _ := by ring

end Multi
