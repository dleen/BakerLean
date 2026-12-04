/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Stage
import BakerLean.Multi.Iterate

/-!
# The stage lemma from uniform bounds

`Multi.stage_of_bounds` derives the hypotheses of `Multi.stage` from uniform bounds that do not
change during the descent (the boxes shrink, the coefficients are a subfamily):

* `|c_t| ≤ C`, `|p_{t,k}| ≤ P` (`P ≥ 1`), `|θ_t| ≤ Θ`, `0 ≤ ⟨t, ℓ⟩ ≤ L`, `|θ_t - ⟨t, ℓ⟩| ≤ δ`
  on the initial box `T₀ ⊇ T`;
* with `W = |box T₀| C P^{Kmax}` (`wB`) and `errB S L δ = e^{2SL} · 2Sδ e^{2Sδ}`, the two
  conditions
  `(3S/(R - 2S + 1))^{mS} · W e^{RΘ} · (W e^{SL})^{2^n - 1} ≤ 1/2` (the Schwarz gain beats the
  size; independent of `δ`) and
  `W e^Θ errB · (W e^{SL})^{2^n - 1} · 3 S m² (3S(R + 2S))^{mS} < 1/2` (`δ` is small).
-/

open Finset

namespace Multi

variable {n d : ℕ}

/-! ### Elementary estimates -/

lemma abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  rcases le_or_gt 0 z with hz | hz
  · have h0 : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    rw [abs_of_nonneg hz, abs_of_nonneg h0]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
    have h2 : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2] at h1
    linarith
  · have h0 : Real.exp z - 1 < 0 := by
      have := Real.exp_lt_exp.2 hz
      rw [Real.exp_zero] at this
      linarith
    rw [abs_of_neg hz, abs_of_neg h0]
    have h1 := Real.add_one_le_exp z
    have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith : 0 ≤ -z))
      (by linarith : 0 ≤ -z)
    linarith

lemma abs_exp_sub_exp_le {x y X D : ℝ} (hx : |x| ≤ X) (hxy : |y - x| ≤ D) :
    |Real.exp y - Real.exp x| ≤ Real.exp X * (D * Real.exp D) := by
  have h : Real.exp y - Real.exp x = Real.exp x * (Real.exp (y - x) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos x)]
  have h1 : Real.exp x ≤ Real.exp X := Real.exp_le_exp.2 (le_trans (le_abs_self x) hx)
  have h2 : |Real.exp (y - x) - 1| ≤ D * Real.exp D :=
    (abs_exp_sub_one_le _).trans (mul_le_mul hxy (Real.exp_le_exp.2 hxy) (Real.exp_pos _).le
      (le_trans (abs_nonneg _) hxy))
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos X).le

lemma box_mono {T T₀ : Fin n → ℕ} (h : ∀ j, T j ≤ T₀ j) {t : Fin n → ℕ} (ht : t ∈ box T) :
    t ∈ box T₀ :=
  mem_box.2 fun j => lt_of_lt_of_le (mem_box.1 ht j) (h j)

lemma sum_box_le {T T₀ : Fin n → ℕ} (h : ∀ j, T j ≤ T₀ j) {f : (Fin n → ℕ) → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ t ∈ box T, f t ≤ B) :
    ∑ t ∈ box T, f t ≤ (∏ j, (T₀ j : ℝ)) * B := by
  have hcard : ((box T).card : ℝ) ≤ ∏ j, (T₀ j : ℝ) := by
    simp only [box, Fintype.card_piFinset, card_range]
    push_cast
    exact prod_le_prod (fun _ _ => by positivity) fun j _ => by exact_mod_cast h j
  calc ∑ t ∈ box T, f t ≤ ∑ t ∈ box T, B := sum_le_sum hf
    _ = (box T).card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB0

lemma abs_pmon_le {A : Matrix (Fin d) (Fin n) ℤ} {t : Fin n → ℕ} {P : ℝ} (hP1 : 1 ≤ P)
    (hP : ∀ k, |(pvec A t k : ℝ)| ≤ P) {σ : Fin d → ℕ} {K : ℕ} (hσ : ∑ k, σ k ≤ K) :
    |(pmon A t σ : ℝ)| ≤ P ^ K := by
  simp only [pmon]
  push_cast
  rw [abs_prod]
  calc ∏ k, |(pvec A t k : ℝ) ^ σ k| ≤ ∏ k, P ^ σ k := by
        refine prod_le_prod (fun k _ => abs_nonneg _) fun k _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hP k) _
    _ = P ^ ∑ k, σ k := prod_pow_eq_pow_sum _ _ _
    _ ≤ P ^ K := pow_le_pow_right₀ hP1 hσ

/-! ### The bounds -/

/-- `W = |box T₀| · C · P^K`. -/
noncomputable def wB (T₀ : Fin n → ℕ) (C P : ℝ) (K : ℕ) : ℝ := (∏ j, (T₀ j : ℝ)) * C * P ^ K

/-- `e^{2SL} · 2Sδ e^{2Sδ}`. -/
noncomputable def errB (S : ℕ) (L δ : ℝ) : ℝ :=
  Real.exp (2 * S * L) * (2 * S * δ * Real.exp (2 * S * δ))

lemma errB_nonneg {S : ℕ} {L δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ errB S L δ := by
  unfold errB
  positivity

variable {A : Matrix (Fin d) (Fin n) ℤ} (v : Fin d → ℝ)

/-- **The stage lemma from uniform bounds.** -/
theorem stage_of_bounds {N : Fin n → ℕ} (hN : ∀ j, 0 < N j) {T₀ T : Fin n → ℕ}
    (hT : ∀ j, T j ≤ T₀ j) {c : (Fin n → ℕ) → ℤ} {C : ℝ} (hc : ∀ t, |(c t : ℝ)| ≤ C)
    {P Θ L δ : ℝ} (hP1 : 1 ≤ P) (hP : ∀ t ∈ box T₀, ∀ k, |(pvec A t k : ℝ)| ≤ P)
    (hΘ0 : 0 ≤ Θ) (hΘ : ∀ t ∈ box T₀, |theta A v t| ≤ Θ)
    (hL : ∀ t ∈ box T₀, ∑ j, (t j : ℝ) * Real.log (N j) ≤ L) (hL0 : 0 ≤ L) (hδ0 : 0 ≤ δ)
    (hδ : ∀ t ∈ box T₀, |theta A v t - ∑ j, (t j : ℝ) * Real.log (N j)| ≤ δ)
    {K K' Kmax S m : ℕ} (hKm : K' + m ≤ K) (hK' : K' ≤ Kmax) (hm : 1 ≤ m) {R : ℝ}
    (hR : 2 * (S : ℝ) ≤ R) (hW1 : 1 ≤ wB T₀ C P Kmax)
    (hi : (3 * S / (R - (2 * S - 1))) ^ (m * S) * (wB T₀ C P Kmax * Real.exp (R * Θ)) *
      (wB T₀ C P Kmax * Real.exp (S * L)) ^ (2 ^ n - 1) ≤ 1 / 2)
    (hii : wB T₀ C P Kmax * Real.exp Θ * errB S L δ *
      (wB T₀ C P Kmax * Real.exp (S * L)) ^ (2 ^ n - 1) *
      (3 * S * m ^ 2 * (3 * S * (R + 2 * S)) ^ (m * S)) < 1 / 2)
    (hV : Van A (fun j => (N j : ℚ)) T c K S) : HVan A (fun j => (N j : ℚ)) T c K' S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · intro σ _ u hu
    exact absurd hu (Nat.not_lt_zero u)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hc 0)
  have hR0 : 0 ≤ R := by linarith
  have hW0 : 0 < wB T₀ C P Kmax := by linarith
  have hℓ0 : ∀ t : Fin n → ℕ, 0 ≤ ∑ j, (t j : ℝ) * Real.log (N j) := fun t =>
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (hN j)))
  have hmon : ∀ t ∈ box T, ∀ σ : Fin d → ℕ, ∑ k, σ k < K' →
      |(c t : ℝ)| * |(pmon A t σ : ℝ)| ≤ C * P ^ Kmax := fun t ht σ hσ =>
    mul_le_mul (hc t) (abs_pmon_le hP1 (hP t (box_mono hT ht)) (by omega)) (abs_nonneg _) hC0
  have hE0 := errB_nonneg (S := S) (L := L) hδ0
  have hs : ∀ u < S, ((2 * u + 1 : ℕ) : ℝ) ≤ 2 * S := fun u hu => by
    have : (u : ℝ) + 1 ≤ S := by exact_mod_cast hu
    push_cast
    linarith
  have hwB : wB T₀ C P Kmax = (∏ j, (T₀ j : ℝ)) * (C * P ^ Kmax) := by
    unfold wB
    ring
  have hRρ : 1 ≤ R - (2 * S - 1) := by linarith
  refine stage v hN hKm hV (R := R) (ε := wB T₀ C P Kmax * Real.exp Θ * errB S L δ)
    (F := wB T₀ C P Kmax * Real.exp (R * Θ)) (η := wB T₀ C P Kmax * Real.exp Θ * errB S L δ)
    (M := wB T₀ C P Kmax * Real.exp (S * L)) (by positivity) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
  · -- small jets
    intro σ hσ u hu
    have hs0 : (0 : ℝ) ≤ ((2 * u + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hwB, mul_assoc, mul_assoc]
    refine sum_box_le hT (by positivity) fun t ht => ?_
    have h2 : Real.exp |theta A v t| ≤ Real.exp Θ := Real.exp_le_exp.2 (hΘ t (box_mono hT ht))
    have h3 : |Real.exp (theta A v t * ((2 * u + 1 : ℕ) : ℝ)) -
        Real.exp (((2 * u + 1 : ℕ) : ℝ) * ∑ j, (t j : ℝ) * Real.log (N j))| ≤ errB S L δ := by
      refine abs_exp_sub_exp_le ?_ ?_
      · rw [abs_of_nonneg (mul_nonneg hs0 (hℓ0 t))]
        exact mul_le_mul (hs u hu) (hL t (box_mono hT ht)) (hℓ0 t) (by positivity)
      · rw [show theta A v t * ((2 * u + 1 : ℕ) : ℝ) -
            ((2 * u + 1 : ℕ) : ℝ) * ∑ j, (t j : ℝ) * Real.log (N j) =
            ((2 * u + 1 : ℕ) : ℝ) * (theta A v t - ∑ j, (t j : ℝ) * Real.log (N j)) by ring,
          abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul (hs u hu) (hδ t (box_mono hT ht)) (abs_nonneg _) (by positivity)
    calc |(c t : ℝ)| * |(pmon A t σ : ℝ)| * Real.exp |theta A v t| *
          |Real.exp (theta A v t * ((2 * u + 1 : ℕ) : ℝ)) -
            Real.exp (((2 * u + 1 : ℕ) : ℝ) * ∑ j, (t j : ℝ) * Real.log (N j))|
        = (|(c t : ℝ)| * |(pmon A t σ : ℝ)|) * (Real.exp |theta A v t| *
          |Real.exp (theta A v t * ((2 * u + 1 : ℕ) : ℝ)) -
            Real.exp (((2 * u + 1 : ℕ) : ℝ) * ∑ j, (t j : ℝ) * Real.log (N j))|) := by ring
      _ ≤ (C * P ^ Kmax) * (Real.exp Θ * errB S L δ) :=
        mul_le_mul (hmon t ht σ hσ) (mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity) (by positivity)
  · -- the bound on the circle
    intro σ hσ
    rw [hwB, mul_assoc]
    refine sum_box_le hT (by positivity) fun t ht => ?_
    exact mul_le_mul (hmon t ht σ hσ)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hΘ t (box_mono hT ht)) hR0))
      (Real.exp_pos _).le (by positivity)
  · -- `Ghalf` against `g(s/2)`
    intro σ hσ u hu
    have hs0 : (0 : ℝ) ≤ ((2 * u + 1 : ℕ) : ℝ) / 2 := by positivity
    have hs2 : ((2 * u + 1 : ℕ) : ℝ) / 2 ≤ 2 * S := by linarith [hs u hu]
    rw [hwB, mul_assoc, mul_assoc]
    refine sum_box_le hT (by positivity) fun t ht => ?_
    have h3 : |Real.exp (((2 * u + 1 : ℕ) : ℝ) / 2 * ∑ j, (t j : ℝ) * Real.log (N j)) -
        Real.exp (theta A v t * (((2 * u + 1 : ℕ) : ℝ) / 2))| ≤ errB S L δ := by
      rw [abs_sub_comm]
      refine abs_exp_sub_exp_le ?_ ?_
      · rw [abs_of_nonneg (mul_nonneg hs0 (hℓ0 t))]
        exact mul_le_mul hs2 (hL t (box_mono hT ht)) (hℓ0 t) (by positivity)
      · rw [show theta A v t * (((2 * u + 1 : ℕ) : ℝ) / 2) -
            ((2 * u + 1 : ℕ) : ℝ) / 2 * ∑ j, (t j : ℝ) * Real.log (N j) =
            ((2 * u + 1 : ℕ) : ℝ) / 2 * (theta A v t - ∑ j, (t j : ℝ) * Real.log (N j)) by ring,
          abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul hs2 (hδ t (box_mono hT ht)) (abs_nonneg _) (by positivity)
    have h4 : errB S L δ ≤ Real.exp Θ * errB S L δ :=
      le_mul_of_one_le_left hE0 (Real.one_le_exp hΘ0)
    exact mul_le_mul (hmon t ht σ hσ) (h3.trans h4) (abs_nonneg _) (by positivity)
  · -- `M ≥ 1`
    calc (1 : ℝ) ≤ wB T₀ C P Kmax := hW1
      _ ≤ wB T₀ C P Kmax * Real.exp (S * L) :=
        le_mul_of_one_le_right hW0.le (Real.one_le_exp (by positivity))
  · -- Liouville's `M`
    intro σ hσ u hu
    rw [hwB, mul_assoc]
    refine sum_box_le hT (by positivity) fun t ht => ?_
    rw [prod_sqrt_pow_eq_exp hN t (2 * u + 1)]
    refine mul_le_mul (hmon t ht σ hσ) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity)
    have : ((2 * u + 1 : ℕ) : ℝ) / 2 ≤ S := by
      have : (u : ℝ) + 1 ≤ S := by exact_mod_cast hu
      push_cast
      linarith
    exact mul_le_mul this (hL t (box_mono hT ht)) (hℓ0 t) (by positivity)
  · -- the final inequality
    set ε := wB T₀ C P Kmax * Real.exp Θ * errB S L δ with hεdef
    set G := (wB T₀ C P Kmax * Real.exp (S * L)) ^ (2 ^ n - 1) with hGdef
    set a := (3 * (S : ℝ) / (R - (2 * S - 1))) ^ (m * S) with hadef
    set Z := (3 * (S : ℝ) * (R + 2 * S)) ^ (m * S) with hZdef
    have hε0 : 0 ≤ ε := by positivity
    have hG : 0 < G := by positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hSm : (1 : ℝ) ≤ S * m ^ 2 := by nlinarith
    have hZ1 : 1 ≤ Z := one_le_pow₀ (by nlinarith)
    have h3 : (3 * (S : ℝ)) ^ (m * S) ≤ Z :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) (by linarith)) _
    have h4 : a * (R + (2 * S - 1)) ^ (m * S) ≤ Z := by
      rw [hadef, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (by linarith)) ?_ _
      calc 3 * (S : ℝ) / (R - (2 * S - 1)) * (R + (2 * S - 1))
          ≤ 3 * S * (R + (2 * S - 1)) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hRρ) (by linarith)
        _ ≤ 3 * S * (R + 2 * S) := by nlinarith
    have e1 : (S : ℝ) * m ^ 2 * ε * (3 * S) ^ (m * S) ≤ S * m ^ 2 * ε * Z :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e2 : a * ((S : ℝ) * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S)) ≤ S * m ^ 2 * ε * Z := by
      calc a * ((S : ℝ) * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S))
          = S * m ^ 2 * ε * (a * (R + (2 * S - 1)) ^ (m * S)) := by ring
        _ ≤ S * m ^ 2 * ε * Z := mul_le_mul_of_nonneg_left h4 (by positivity)
    have e3 : ε ≤ S * m ^ 2 * ε * Z := by
      have : 1 ≤ S * m ^ 2 * Z := one_le_mul_of_one_le_of_one_le hSm hZ1
      nlinarith
    have hsum : (S : ℝ) * m ^ 2 * ε * (3 * S) ^ (m * S) +
        a * (wB T₀ C P Kmax * Real.exp (R * Θ) + S * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S)) +
        ε ≤ a * (wB T₀ C P Kmax * Real.exp (R * Θ)) + ε * (3 * S * m ^ 2 * Z) := by
      nlinarith
    rw [lt_div_iff₀ hG]
    calc ((S : ℝ) * m ^ 2 * ε * (3 * S) ^ (m * S) +
          a * (wB T₀ C P Kmax * Real.exp (R * Θ) + S * m ^ 2 * ε * (R + (2 * S - 1)) ^ (m * S)) +
          ε) * G
        ≤ (a * (wB T₀ C P Kmax * Real.exp (R * Θ)) + ε * (3 * S * m ^ 2 * Z)) * G :=
          mul_le_mul_of_nonneg_right hsum hG.le
      _ = a * (wB T₀ C P Kmax * Real.exp (R * Θ)) * G + ε * G * (3 * S * m ^ 2 * Z) := by ring
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt hi hii
      _ = 1 := by norm_num

end Multi
