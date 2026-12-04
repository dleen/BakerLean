/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Descent
import Mathlib.NumberTheory.SiegelsLemma

/-!
# The base stage: Siegel's lemma

`Multi.siegel_base`: for positive integers `N_j`, if the box `T₀` has at least twice as many
points as there are equations (`2 K₀^d S ≤ ∏_j T₀_j`), there is a nonzero integer family `c`,
supported in the box, with `Van K₀ S` and `|c_t| ≤ |box| · H`, where `H` bounds the coefficients
`|p_t^σ| ∏_j N_j^{t_j s}` of the linear system.

`Multi.exists_int_vec_of_bound` is Mathlib's Siegel lemma
(`Int.Matrix.exists_ne_zero_int_vec_norm_le`) with an explicit entry bound and the exponent
`m / (n - m) ≤ 1`.
-/

open Finset

namespace Multi

variable {n d : ℕ}

section

attribute [local instance] Matrix.seminormedAddCommGroup

/-- Siegel's lemma with an explicit entry bound, for at least twice as many unknowns as
equations. -/
lemma exists_int_vec_of_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℤ) {H : ℝ}
    (hH : 1 ≤ H) (hB : ∀ i j, |(B i j : ℝ)| ≤ H) (hm : 0 < Fintype.card ι)
    (hn : 2 * Fintype.card ι ≤ Fintype.card κ) :
    ∃ x : κ → ℤ, x ≠ 0 ∧ B.mulVec x = 0 ∧ ∀ j, |(x j : ℝ)| ≤ Fintype.card κ * H := by
  obtain ⟨x, hx0, hBx, hxn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B (by omega) hm
  refine ⟨x, hx0, hBx, fun j => ?_⟩
  have h1 : |(x j : ℝ)| ≤ ‖x‖ := by
    rw [← Int.norm_eq_abs]
    exact norm_le_pi_norm x j
  have h2 : max 1 ‖B‖ ≤ H := max_le hH ((Matrix.norm_le_iff (by linarith)).2 fun i j => by
    rw [Int.norm_eq_abs]
    exact hB i j)
  have hn' : (2 * Fintype.card ι : ℝ) ≤ Fintype.card κ := by exact_mod_cast hn
  have hm' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hm
  have hpos : (0 : ℝ) < Fintype.card κ - Fintype.card ι := by linarith
  have he1 : (Fintype.card ι : ℝ) / (Fintype.card κ - Fintype.card ι) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have he0 : 0 ≤ (Fintype.card ι : ℝ) / (Fintype.card κ - Fintype.card ι) :=
    div_nonneg hm'.le hpos.le
  have hι1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have hκH : 1 ≤ (Fintype.card κ : ℝ) * H :=
    one_le_mul_of_one_le_of_one_le (by linarith) hH
  calc |(x j : ℝ)| ≤ ‖x‖ := h1
    _ ≤ _ := hxn
    _ ≤ (Fintype.card κ * H) ^ ((Fintype.card ι : ℝ) / (Fintype.card κ - Fintype.card ι)) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)) he0
    _ ≤ (Fintype.card κ * H) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hκH he1
    _ = _ := Real.rpow_one _

end

lemma card_box (T : Fin n → ℕ) : (box T).card = ∏ j, T j := by
  simp [box]

/-- The equations: `σ` with `|σ| < K`. -/
def eqSet (d K : ℕ) : Finset (Fin d → ℕ) := (box fun _ => K).filter fun σ => ∑ k, σ k < K

lemma card_eqSet_le (d K : ℕ) : (eqSet d K).card ≤ K ^ d := by
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_box]
  simp

lemma mem_eqSet {K : ℕ} {σ : Fin d → ℕ} (hσ : ∑ k, σ k < K) : σ ∈ eqSet d K :=
  mem_filter.2 ⟨mem_box.2 fun k => lt_of_le_of_lt
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)) hσ, hσ⟩

/-- **The base stage.** -/
theorem siegel_base (A : Matrix (Fin d) (Fin n) ℤ) (N : Fin n → ℕ) (T₀ : Fin n → ℕ)
    {K₀ S : ℕ} (hK₀ : 0 < K₀) (hS : 0 < S) {H : ℝ} (hH1 : 1 ≤ H)
    (hH : ∀ σ : Fin d → ℕ, ∑ k, σ k < K₀ → ∀ u < S, ∀ t ∈ box T₀,
      |(pmon A t σ : ℝ)| * ∏ j, (N j : ℝ) ^ (t j * (2 * u + 1)) ≤ H)
    (hcount : 2 * (K₀ ^ d * S) ≤ ∏ j, T₀ j) :
    ∃ c : (Fin n → ℕ) → ℤ, (∀ t, |(c t : ℝ)| ≤ (∏ j, T₀ j : ℕ) * H) ∧
      (∀ t, c t ≠ 0 → t ∈ box T₀) ∧ (∃ t, c t ≠ 0) ∧ Van A (fun j => (N j : ℚ)) T₀ c K₀ S := by
  classical
  let B : Matrix (eqSet d K₀ × Fin S) (box T₀) ℤ := Matrix.of fun p t =>
    pmon A t.1 p.1.1 * ∏ j, (N j : ℤ) ^ (t.1 j * (2 * (p.2 : ℕ) + 1))
  have hB : ∀ p t, |(B p t : ℝ)| ≤ H := by
    rintro ⟨⟨σ, hσ⟩, u⟩ ⟨t, ht⟩
    have hσ' : ∑ k, σ k < K₀ := (mem_filter.1 hσ).2
    refine le_trans (le_of_eq ?_) (hH σ hσ' u u.2 t ht)
    simp only [B, Matrix.of_apply]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ j, (N j : ℝ) ^ (t j * (2 * u + 1)))]
  have hcardι : Fintype.card (eqSet d K₀ × Fin S) = (eqSet d K₀).card * S := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have hcardκ : Fintype.card (box T₀) = ∏ j, T₀ j := by
    rw [Fintype.card_coe, card_box]
  have h0 : (0 : Fin d → ℕ) ∈ eqSet d K₀ := mem_eqSet (by simpa using hK₀)
  have hm : 0 < Fintype.card (eqSet d K₀ × Fin S) := by
    rw [hcardι]
    exact Nat.mul_pos (card_pos.2 ⟨0, h0⟩) hS
  have hn : 2 * Fintype.card (eqSet d K₀ × Fin S) ≤ Fintype.card (box T₀) := by
    rw [hcardι, hcardκ]
    refine le_trans ?_ hcount
    have := card_eqSet_le d K₀
    gcongr
  obtain ⟨x, hx0, hBx, hxb⟩ := exists_int_vec_of_bound B hH1 hB hm hn
  let c : (Fin n → ℕ) → ℤ := fun t => if h : t ∈ box T₀ then x ⟨t, h⟩ else 0
  have hc : ∀ t : box T₀, c t = x t := fun t => by simp [c, t.2]
  refine ⟨c, fun t => ?_, fun t ht => ?_, ?_, ?_⟩
  · by_cases h : t ∈ box T₀
    · have := hxb ⟨t, h⟩
      rw [hcardκ] at this
      simpa [c, h] using this
    · simp only [c, h, dite_false, Int.cast_zero, abs_zero]
      positivity
  · by_contra h
    exact ht (by simp [c, h])
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hx0
    exact ⟨t, by rw [hc]; exact ht⟩
  · intro σ hσ u hu
    have h1 := congrFun hBx (⟨σ, mem_eqSet hσ⟩, ⟨u, hu⟩)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, B] at h1
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) h1
    push_cast at h2
    rw [Gint, ← sum_coe_sort (box T₀)]
    refine Eq.trans (Fintype.sum_congr _ _ fun t => ?_) h2
    rw [hc]
    ring

end Multi
