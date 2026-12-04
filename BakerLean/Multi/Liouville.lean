/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Kummer
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Liouville's inequality in `ℚ(√m_1, …, √m_n)`

`Multi.one_le_abs_mul_pow`: let `m_j` be natural numbers, `a_t` integers and `e t j` natural
exponents. If `x = ∑_t a_t ∏_j √m_j ^ e_{t j} ≠ 0` and `M ≥ 1` bounds
`∑_t |a_t| ∏_j √m_j ^ e_{t j}`, then `1 ≤ |x| · M ^ (2^n - 1)`.

Proof: `x` lies in `K = ℚ(√m_j)`, of degree `d ≤ 2^n` (`Multi.finrank_sqrtField_le`). It is an
algebraic integer, so its norm `N_{K/ℚ}(x) = ∏_σ σ(x)` is a nonzero integer. Every embedding
`σ : K → ℂ` has `|σ(√m_j)| = √m_j`, so `|σ x| ≤ M`; one of the embeddings is the identity.

No Kummer hypothesis is needed here: it is used only in the descent step.
-/

open Finset

namespace Multi

variable {ι T : Type*} [Fintype ι] [Fintype T]

/-- **Liouville's inequality in a multiquadratic field.** -/
theorem one_le_abs_mul_pow (m : ι → ℕ) (a : T → ℤ) (e : T → ι → ℕ)
    (hx : ∑ t, (a t : ℝ) * ∏ j, Real.sqrt (m j) ^ e t j ≠ 0) {M : ℝ} (hM1 : 1 ≤ M)
    (hM : ∑ t, |(a t : ℝ)| * ∏ j, Real.sqrt (m j) ^ e t j ≤ M) :
    1 ≤ |∑ t, (a t : ℝ) * ∏ j, Real.sqrt (m j) ^ e t j| * M ^ (2 ^ Fintype.card ι - 1) := by
  classical
  set α : ι → ℚ := fun j => (m j : ℚ) with hα
  have hαpos : ∀ j, 0 ≤ α j := fun j => Nat.cast_nonneg _
  set K := sqrtField α univ
  have hsq : ∀ j, Real.sqrt (α j) = Real.sqrt (m j) := fun j => by simp [α]
  have hu : ∀ j, Real.sqrt (m j) ∈ K := fun j => hsq j ▸ sqrt_mem_sqrtField α (mem_univ j)
  have : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨j, -, rfl⟩
    refine IsIntegral.of_pow two_pos ?_
    rw [Real.sq_sqrt (by exact_mod_cast hαpos j), ← eq_ratCast (algebraMap ℚ ℝ)]
    exact isIntegral_algebraMap
  let u : ι → K := fun j => ⟨Real.sqrt (m j), hu j⟩
  have hu2 : ∀ j, u j ^ 2 = (m j : K) := fun j =>
    Subtype.ext (by simp [u, Real.sq_sqrt (Nat.cast_nonneg _)])
  have huint : ∀ j, IsIntegral ℤ (u j) := fun j => by
    refine IsIntegral.of_pow two_pos ?_
    rw [hu2]
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (m j : ℤ))
  let xK : K := ∑ t, (a t : K) * ∏ j, u j ^ e t j
  have hxK : (xK : ℝ) = ∑ t, (a t : ℝ) * ∏ j, Real.sqrt (m j) ^ e t j := by
    simp [xK, u]
  have hxK0 : xK ≠ 0 := by
    intro h
    apply hx
    rw [← hxK, h]
    rfl
  have hxint : IsIntegral ℤ xK := by
    refine IsIntegral.sum _ fun t _ => IsIntegral.mul ?_
      (IsIntegral.prod _ fun j _ => (huint j).pow _)
    simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := a t)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = Algebra.norm ℚ xK :=
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hxint)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact hxK0 hn
  have hprod : (n : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ xK := by
    rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ xK, ← hn]
    simp
  have hσu : ∀ σ : K →ₐ[ℚ] ℂ, ∀ j, ‖σ (u j)‖ = Real.sqrt (m j) := by
    intro σ j
    have h2 : σ (u j) ^ 2 = (m j : ℂ) := by rw [← map_pow, hu2, map_natCast]
    have h3 : ‖σ (u j)‖ ^ 2 = (m j : ℝ) := by rw [← norm_pow, h2, Complex.norm_natCast]
    rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  have hσx : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ xK‖ ≤ M := by
    intro σ
    refine le_trans ?_ hM
    simp only [xK, map_sum, map_mul, map_prod, map_pow, map_intCast]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun t _ => ?_
    rw [norm_mul, norm_prod, Complex.norm_intCast]
    congr 1
    exact prod_congr rfl fun j _ => by rw [norm_pow, hσu]
  let σ0 : K →ₐ[ℚ] ℂ := (Complex.ofRealAm.restrictScalars ℚ).comp K.val
  have hσ0 : ‖σ0 xK‖ = |∑ t, (a t : ℝ) * ∏ j, Real.sqrt (m j) ^ e t j| := by
    rw [← hxK]
    change ‖((xK : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) ≤ 2 ^ Fintype.card ι := by
    rw [AlgHom.card]
    simpa using finrank_sqrtField_le α hαpos univ
  calc (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    _ = ‖∏ σ : K →ₐ[ℚ] ℂ, σ xK‖ := by rw [← hprod, Complex.norm_intCast]
    _ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ xK‖ := norm_prod _ _
    _ = ‖σ0 xK‖ * ∏ σ ∈ univ.erase σ0, ‖σ xK‖ := (mul_prod_erase _ _ (mem_univ σ0)).symm
    _ ≤ ‖σ0 xK‖ * M ^ (2 ^ Fintype.card ι - 1) := by
      gcongr
      calc ∏ σ ∈ univ.erase σ0, ‖σ xK‖ ≤ ∏ σ ∈ univ.erase σ0, M :=
            prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => hσx σ
        _ = M ^ (univ.erase σ0).card := prod_const _
        _ ≤ M ^ (2 ^ Fintype.card ι - 1) := by
          refine pow_le_pow_right₀ hM1 ?_
          rw [card_erase_of_mem (mem_univ _), card_univ]
          omega
    _ = _ := by rw [hσ0]

end Multi
