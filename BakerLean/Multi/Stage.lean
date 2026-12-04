/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.ExpPoly
import BakerLean.Multi.ApproxSchwarz
import BakerLean.Multi.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Trigonometric

/-!
# One stage of the descent: `Van K S ⇒ HVan K' S`

Let `α_j = N_j` be positive integers, `ℓ_j = log N_j`, and `θ_t = ∑_k p_{t,k} v_k` (in the
application `θ_t = ⟨t, ℓ⟩ - t_n Λ / b_n`, so `θ_t ≈ ⟨t, ℓ⟩` when `Λ` is small).

`Multi.stage`: assume `Van K S` (exact vanishing of `∑_t c_t p_t^σ ∏_j N_j^{t_j s}` at the odd
`s < 2S`, `|σ| < K`) and `K' + m ≤ K`. For `|σ| < K'` the entire function
`g_σ(z) = ∑_t c_t p_t^σ e^{θ_t z}` has jets of order `m` at the nodes `1, 3, …, 2S-1` bounded by
`κ! ε` (`Multi.norm_iteratedDeriv_gfun_le`), so the approximate Schwarz lemma bounds `g_σ` at the
half points `s/2`, and `Ghalf σ s` differs from `g_σ(s/2)` by at most `η`. If the resulting bound
is below Liouville's lower bound `M^{-(2^n - 1)}`, then `Ghalf σ s = 0`: this is `HVan K' S`.
The quantities `ε, F, η, M` are left abstract here; explicit choices come later.
-/

open Finset

namespace Multi

variable {n d : ℕ}

/-! ### The odd nodes -/

/-- The nodes `1, 3, …, 2S - 1`. -/
noncomputable def oddNode (S : ℕ) (i : Fin S) : ℂ := ((2 * (i : ℕ) + 1 : ℕ) : ℂ)

lemma oddNode_sep {S : ℕ} (i j : Fin S) (hij : i ≠ j) : 2 ≤ ‖oddNode S i - oddNode S j‖ := by
  have hne : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := by
    intro h
    exact hij (Fin.ext (by exact_mod_cast h))
  have h : oddNode S i - oddNode S j = ((2 * ((i : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [oddNode]
    push_cast
    ring
  have h2 : 2 ≤ |2 * ((i : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ)| := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      omega
  rw [h, Complex.norm_intCast]
  exact_mod_cast h2

lemma norm_oddNode_le {S : ℕ} (i : Fin S) : ‖oddNode S i‖ ≤ 2 * S - 1 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ S := by exact_mod_cast Nat.succ_le_of_lt i.2
  simp only [oddNode, Complex.norm_natCast]
  push_cast
  linarith

/-! ### Bounds for `g_σ` -/

section

variable {A : Matrix (Fin d) (Fin n) ℤ} {T : Fin n → ℕ} {c : (Fin n → ℕ) → ℤ} (v : Fin d → ℝ)

lemma norm_gfun_le (σ : Fin d → ℕ) {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖gfun A T c v σ w‖ ≤
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| * Real.exp (R * |theta A v t|) := by
  unfold gfun
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_exp]
  gcongr
  calc ((theta A v t : ℂ) * w).re ≤ ‖(theta A v t : ℂ) * w‖ := Complex.re_le_norm _
    _ = |theta A v t| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |theta A v t| * R := by gcongr
    _ = R * |theta A v t| := mul_comm _ _

lemma gfun_ofReal (σ : Fin d → ℕ) (x : ℝ) :
    gfun A T c v σ x =
      ((∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * Real.exp (theta A v t * x) : ℝ) : ℂ) := by
  simp [gfun]

end

lemma prod_sqrt_pow_eq_exp {N : Fin n → ℕ} (hN : ∀ j, 0 < N j) (t : Fin n → ℕ) (s : ℕ) :
    ∏ j, Real.sqrt (N j) ^ (t j * s) =
      Real.exp ((s : ℝ) / 2 * ∑ j, (t j : ℝ) * Real.log (N j)) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  have hpos : (0 : ℝ) < N j := by exact_mod_cast hN j
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    Real.rpow_def_of_pos hpos]
  congr 1
  push_cast
  ring

/-! ### The stage lemma -/

variable {A : Matrix (Fin d) (Fin n) ℤ} {T : Fin n → ℕ} {c : (Fin n → ℕ) → ℤ} (v : Fin d → ℝ)

/-- **One stage**: exact vanishing at the odd integers `s < 2S` (to order `K` in `σ`) forces
exact vanishing at the half points `s/2` (to order `K' ≤ K - m`), provided the analytic upper
bound is below Liouville's lower bound. -/
theorem stage {N : Fin n → ℕ} (hN : ∀ j, 0 < N j) {K K' S m : ℕ} (hKm : K' + m ≤ K)
    (hV : Van A (fun j => (N j : ℚ)) T c K S)
    {ε R F η M : ℝ} (hε : 0 ≤ ε) (hR : 2 * (S : ℝ) - 1 < R)
    (hjet : ∀ σ : Fin d → ℕ, ∑ k, σ k < K' → ∀ u < S,
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| * Real.exp |theta A v t| *
        |Real.exp (theta A v t * (2 * u + 1 : ℕ)) -
          Real.exp ((2 * u + 1 : ℕ) * ∑ j, (t j : ℝ) * Real.log (N j))| ≤ ε)
    (hF : ∀ σ : Fin d → ℕ, ∑ k, σ k < K' →
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| * Real.exp (R * |theta A v t|) ≤ F)
    (hη : ∀ σ : Fin d → ℕ, ∑ k, σ k < K' → ∀ u < S,
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| *
        |Real.exp (((2 * u + 1 : ℕ) : ℝ) / 2 * ∑ j, (t j : ℝ) * Real.log (N j)) -
          Real.exp (theta A v t * (((2 * u + 1 : ℕ) : ℝ) / 2))| ≤ η)
    (hM1 : 1 ≤ M)
    (hM : ∀ σ : Fin d → ℕ, ∑ k, σ k < K' → ∀ u < S,
      ∑ t ∈ box T, |(c t : ℝ)| * |(pmon A t σ : ℝ)| *
        ∏ j, Real.sqrt (N j) ^ (t j * (2 * u + 1)) ≤ M)
    (hineq : S * m ^ 2 * ε * (3 * S) ^ (m * S) +
        (3 * S / (R - (2 * S - 1))) ^ (m * S) *
          (F + S * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S)) + η < 1 / M ^ (2 ^ n - 1)) :
    HVan A (fun j => (N j : ℚ)) T c K' S := by
  intro σ hσ u hu
  by_contra hne
  have hS : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hu' : (u : ℝ) + 1 ≤ S := by exact_mod_cast hu
  have hℓ : ∀ j, Real.exp (Real.log (N j)) = (((N j : ℚ)) : ℝ) := fun j => by
    rw [Real.exp_log (by exact_mod_cast hN j), Rat.cast_natCast]
  -- small jets at the nodes
  have hjet' : ∀ i : Fin S, ∀ κ < m,
      ‖iteratedDeriv κ (gfun A T c v σ) (oddNode S i)‖ ≤ κ.factorial * ε := by
    intro i κ hκ
    refine (norm_iteratedDeriv_gfun_le v (ℓ := fun j => Real.log (N j)) hℓ hV
      (σ := σ) (κ := κ) (by omega) i.2).trans ?_
    exact mul_le_mul_of_nonneg_left (hjet σ hσ i i.2) (by positivity)
  -- the bound on the circle `‖w‖ = R`
  have hF' : ∀ w : ℂ, ‖w‖ = R → ‖gfun A T c v σ w‖ ≤ F := fun w hw =>
    (norm_gfun_le v σ hw.le).trans (hF σ hσ)
  have hF0 : 0 ≤ F := le_trans (sum_nonneg fun t _ => by positivity) (hF σ hσ)
  -- the half point `x = s/2`
  have hx0 : (0 : ℝ) ≤ ((2 * u + 1 : ℕ) : ℝ) / 2 := by positivity
  have hxS : ((2 * u + 1 : ℕ) : ℝ) / 2 ≤ S - 1 / 2 := by
    push_cast
    linarith
  have hnorm : ‖((((2 * u + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ = ((2 * u + 1 : ℕ) : ℝ) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hsch := norm_le_of_small_jets (ζ := oddNode S) (m := m) (f := gfun A T c v σ)
    oddNode_sep (differentiable_gfun A T c v σ) hε hjet' (ρ := 2 * (S : ℝ) - 1)
    norm_oddNode_le hR (by linarith) hF' (z := ((((2 * u + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))
    (by rw [hnorm]; linarith) (by rw [hnorm]; linarith)
  rw [hnorm] at hsch
  -- monotonicity in `s/2 + ρ ≤ 3S`
  have ha0 : 0 ≤ ((2 * u + 1 : ℕ) : ℝ) / 2 + (2 * S - 1) := by linarith
  have ha : ((2 * u + 1 : ℕ) : ℝ) / 2 + (2 * S - 1) ≤ 3 * S := by linarith
  have hRρ : 0 < R - (2 * S - 1) := by linarith
  have hsch' : ‖gfun A T c v σ ((((2 * u + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ ≤
      S * m ^ 2 * ε * (3 * S) ^ (m * S) + (3 * S / (R - (2 * S - 1))) ^ (m * S) *
        (F + S * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S)) := by
    refine hsch.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha _) (by positivity)
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg ha0 hRρ.le)
        (div_le_div_of_nonneg_right ha hRρ.le) _) ?_
      have : 0 ≤ R + (2 * S - 1) := by linarith
      exact add_nonneg hF0 (mul_nonneg (by positivity) (pow_nonneg this _))
  -- compare `Ghalf σ s` with `g_σ(s/2)`
  have hG : |Ghalf A (fun j => (N j : ℚ)) T c σ (2 * u + 1)| ≤
      ‖gfun A T c v σ ((((2 * u + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ + η := by
    rw [gfun_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : |Ghalf A (fun j => (N j : ℚ)) T c σ (2 * u + 1) - ∑ t ∈ box T,
        (c t : ℝ) * (pmon A t σ : ℝ) * Real.exp (theta A v t * (((2 * u + 1 : ℕ) : ℝ) / 2))| ≤
        η := by
      refine le_trans ?_ (hη σ hσ u hu)
      rw [Ghalf, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
      have h1 : ∏ j, Real.sqrt (((N j : ℚ)) : ℝ) ^ (t j * (2 * u + 1)) =
          Real.exp (((2 * u + 1 : ℕ) : ℝ) / 2 * ∑ j, (t j : ℝ) * Real.log (N j)) := by
        rw [← prod_sqrt_pow_eq_exp hN t (2 * u + 1)]
        simp only [Rat.cast_natCast]
      rw [h1, ← mul_sub, abs_mul, abs_mul]
    have := abs_sub_abs_le_abs_sub (Ghalf A (fun j => (N j : ℚ)) T c σ (2 * u + 1))
      (∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) *
        Real.exp (theta A v t * (((2 * u + 1 : ℕ) : ℝ) / 2)))
    linarith
  -- Liouville
  have hGe : Ghalf A (fun j => (N j : ℚ)) T c σ (2 * u + 1) =
      ∑ t : box T, ((c t * pmon A t σ : ℤ) : ℝ) *
        ∏ j, Real.sqrt (N j) ^ ((t : Fin n → ℕ) j * (2 * u + 1)) := by
    rw [Ghalf, ← sum_coe_sort (box T)]
    refine Fintype.sum_congr _ _ fun t => ?_
    push_cast
    rfl
  have hL := one_le_abs_mul_pow N (fun t : box T => c t * pmon A t σ)
    (fun t j => (t : Fin n → ℕ) j * (2 * u + 1)) (by rw [← hGe]; exact hne) hM1 (by
      refine le_trans (le_of_eq ?_) (hM σ hσ u hu)
      rw [← sum_coe_sort (box T)]
      refine Fintype.sum_congr _ _ fun t => ?_
      push_cast
      rw [abs_mul])
  rw [Fintype.card_fin, ← hGe] at hL
  have hMpos : 0 < M ^ (2 ^ n - 1) := by positivity
  have hlt : |Ghalf A (fun j => (N j : ℚ)) T c σ (2 * u + 1)| < 1 / M ^ (2 ^ n - 1) := by
    linarith
  rw [lt_div_iff₀ hMpos] at hlt
  linarith

end Multi
