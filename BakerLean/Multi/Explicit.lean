/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Main
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit lower bound (in terms of an auxiliary size `X`)

`Multi.explicit_bound`: let `n = d + 1`, `N_j` positive integers no nonempty subproduct of which is
a square, `b_j` integers with `b_d ≠ 0` and `|b_j| ≤ B`, `Λ = ∑_j b_j log N_j`. Let `X ≥ 1` with
`log N_j ≤ X`, and naturals `I, m, S` with

* `3X ≤ 2^I`, `I ≥ 1`, `S ≥ 1`,
* `m ≥ 64 · 2^n · n · X`,
* `S ≥ 4 · 2^n · I · log(6BX)`,
* `2 (I m + 1)^d S ∏_j log N_j ≤ X^n` (Siegel).

Then `|Λ| ≥ exp(-Ξ)` with the explicit `Ξ = Multi.xiB d X B I m S`
(roughly `m S log(81 S²) + 2^n (2 (I m + 1) log(6BX) + 4 n S X)`).

Proof: `Multi.main_param` with `T₀_j = ⌈X / log N_j⌉`, `P = 6BX`, `L = 2nX`, `K₀ = I m + 1`,
`R = 25 S`, `C = (3X)^n P^{K₀} e^{2SL}`, `δ = 3X |Λ|`.
-/

open Finset

namespace Multi

variable {d : ℕ}

lemma pow_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

lemma ratio_le_exp_neg_two {S : ℝ} (hS : 1 ≤ S) :
    3 * S / (25 * S - (2 * S - 1)) ≤ Real.exp (-2) := by
  have h1 : 3 * S / (25 * S - (2 * S - 1)) ≤ 3 / 23 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (3 : ℝ) / 23 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    have h4 := Real.exp_pos 1
    rw [h3]
    nlinarith
  linarith

lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

/-- The arithmetic behind the condition `hi`. -/
lemma hi_arith {k n X S I m ℓX ℓP : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hX : 1 ≤ X) (hS1 : 1 ≤ S)
    (hI : 1 ≤ I) (hm : 64 * k * n * X ≤ m) (hS : 4 * k * I * ℓP ≤ S) (hX0 : 0 ≤ ℓX)
    (hXP : ℓX ≤ ℓP) :
    -2 * (m * S) + (2 * n * ℓX + 2 * (I * m + 1) * ℓP + 2 * S * (2 * n * X)) +
      25 * S * (2 * n * X + 1) + (k - 1) * (2 * n * ℓX + 2 * (I * m + 1) * ℓP +
        2 * S * (2 * n * X) + S * (2 * n * X)) ≤ -1 := by
  have hk0 : 0 ≤ k := by linarith
  have hP0 : 0 ≤ ℓP := le_trans hX0 hXP
  have hS0 : 0 ≤ S := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hX0' : 0 ≤ X := by linarith
  have hnXS : 0 ≤ n * X * S := mul_nonneg (mul_nonneg hn0 hX0') hS0
  have hm0 : 0 ≤ m := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk0) hn0) hX0') hm
  have e1 := mul_le_mul_of_nonneg_left hS hm0
  have e2 := mul_le_mul_of_nonneg_left hI (mul_nonneg hk0 hP0)
  have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXP hk0) hn0
  have e3' : n * (4 * k * ℓP) ≤ n * S := mul_le_mul_of_nonneg_left (by linarith) hn0
  have e4 := mul_le_mul_of_nonneg_right hm hS0
  have e5 := mul_le_mul_of_nonneg_right hk hnXS
  have e6 := mul_le_mul_of_nonneg_left hX (mul_nonneg hn0 hS0)
  have e7 := mul_le_mul_of_nonneg_right hn hS0
  have e8 : 0 ≤ n * ℓX := mul_nonneg hn0 hX0
  nlinarith

/-- The exponent `Ξ` of the explicit lower bound. -/
noncomputable def xiB (d : ℕ) (X B : ℝ) (I m S : ℕ) : ℝ :=
  let n : ℝ := d + 1
  let L : ℝ := 2 * n * X
  let w : ℝ := 2 * n * Real.log (3 * X) + 2 * ((I * m + 1 : ℕ) : ℝ) * Real.log (6 * B * X) +
    2 * S * L
  Real.log (3 * X) + 1 + (w + (L + 1) + 2 * S * L + Real.log (2 * S) + 2 * S +
    ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * (w + S * L) + Real.log (3 * S * m ^ 2) +
    ((m * S : ℕ) : ℝ) * Real.log (81 * S ^ 2))

set_option maxHeartbeats 1000000 in
/-- **An explicit lower bound for `n` logarithms**, in terms of an auxiliary size `X`. -/
theorem explicit_bound {N : Fin (d + 1) → ℕ} (hN : ∀ j, 0 < N j)
    (hK : ∀ J : Finset (Fin (d + 1)), J.Nonempty → ¬ IsSquare (∏ j ∈ J, (N j : ℚ)))
    {b : Fin (d + 1) → ℤ} (hb : b (Fin.last d) ≠ 0) {B : ℝ} (hB : ∀ j, |(b j : ℝ)| ≤ B)
    {X : ℝ} (hX1 : 1 ≤ X) (hXa : ∀ j, Real.log (N j) ≤ X) {I m S : ℕ} (hI1 : 1 ≤ I)
    (hI : 3 * X ≤ 2 ^ I) (hS1 : 1 ≤ S) (hm : 64 * 2 ^ (d + 1) * ((d : ℝ) + 1) * X ≤ m)
    (hS : 4 * 2 ^ (d + 1) * I * Real.log (6 * B * X) ≤ S)
    (hSieg : 2 * ((I * m + 1 : ℕ) : ℝ) ^ d * S * ∏ j, Real.log (N j) ≤ X ^ (d + 1)) :
    Real.exp (-xiB d X B I m S) ≤ |∑ j, (b j : ℝ) * Real.log (N j)| := by
  by_contra hlt
  rw [not_le] at hlt
  set Λ := ∑ j, (b j : ℝ) * Real.log (N j) with hΛ
  -- basic facts
  have hN2 : ∀ j, 2 ≤ N j := fun j => by
    have h := hK {j} (singleton_nonempty j)
    rw [prod_singleton] at h
    by_contra h'
    have h1 : N j = 1 := by have := hN j; omega
    exact h (by rw [h1]; exact ⟨1, by norm_num⟩)
  have ha : ∀ j, 1 / 2 ≤ Real.log (N j) := fun j => by
    have h1 : Real.log 2 ≤ Real.log (N j) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2 j)
    have := Real.log_two_gt_d9
    linarith
  have hapos : ∀ j, 0 < Real.log (N j) := fun j => by linarith [ha j]
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ |(b (Fin.last d) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hb
    linarith [hB (Fin.last d)]
  have hX0 : 0 < X := by linarith
  have hS1' : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hI1' : (1 : ℝ) ≤ I := by exact_mod_cast hI1
  set ℓX := Real.log (3 * X) with hℓX
  set ℓP := Real.log (6 * B * X) with hℓP
  have hℓX0 : 0 ≤ ℓX := Real.log_nonneg (by linarith)
  have hℓXP : ℓX ≤ ℓP := Real.log_le_log (by linarith) (by
    have := mul_le_mul_of_nonneg_right hB1 (by linarith : (0 : ℝ) ≤ 6 * X)
    linarith)
  have hℓP0 : 0 ≤ ℓP := le_trans hℓX0 hℓXP
  have hk2 : (2 : ℝ) ≤ 2 ^ (d + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm1 : (1 : ℝ) ≤ m := by
    refine le_trans ?_ hm
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 : (1 : ℝ) ≤ 2 ^ (d + 1) * ((d : ℝ) + 1) := by nlinarith
    nlinarith
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  -- the box
  set T₀ : Fin (d + 1) → ℕ := fun j => ⌈X / Real.log (N j)⌉₊ with hT₀
  have hT1 : ∀ j, 1 ≤ T₀ j := fun j => Nat.ceil_pos.2 (div_pos hX0 (hapos j))
  have hTlow : ∀ j, X ≤ T₀ j * Real.log (N j) := fun j => by
    have := Nat.le_ceil (X / Real.log (N j))
    rwa [div_le_iff₀ (hapos j)] at this
  have hTup : ∀ j, (T₀ j : ℝ) * Real.log (N j) ≤ 2 * X := fun j => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hX0.le (hapos j).le)).le
    have h2 : (T₀ j : ℝ) * Real.log (N j) ≤ (X / Real.log (N j) + 1) * Real.log (N j) :=
      mul_le_mul_of_nonneg_right h1 (hapos j).le
    rw [add_mul, div_mul_cancel₀ _ (hapos j).ne'] at h2
    linarith [hXa j]
  have hT3 : ∀ j, (T₀ j : ℝ) ≤ 3 * X := fun j => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hX0.le (hapos j).le)).le
    have h2 : X / Real.log (N j) ≤ 2 * X := by
      rw [div_le_iff₀ (hapos j)]
      nlinarith [ha j]
    change (T₀ j : ℝ) ≤ X / Real.log (N j) + 1 at h1
    linarith
  -- parameters
  set K₀ := I * m + 1 with hK₀
  set P : ℝ := 6 * B * X with hPdef
  set L : ℝ := 2 * ((d : ℝ) + 1) * X with hLdef
  set C : ℝ := (3 * X) ^ (d + 1) * (P ^ K₀ * Real.exp (2 * S * L)) with hCdef
  set δ : ℝ := 3 * X * |Λ| with hδdef
  set R : ℝ := 25 * S with hRdef
  have hP1 : 1 ≤ P := by
    have := mul_le_mul hB1 hX1 zero_le_one (by linarith)
    rw [hPdef]
    linarith
  have hP0 : 0 < P := by linarith
  have hL0 : 0 ≤ L := by positivity
  have hV : (∏ j, (T₀ j : ℝ)) ≤ (3 * X) ^ (d + 1) := by
    calc (∏ j, (T₀ j : ℝ)) ≤ ∏ _j : Fin (d + 1), 3 * X :=
          prod_le_prod (fun _ _ => by positivity) fun j _ => hT3 j
      _ = (3 * X) ^ (d + 1) := by simp
  have hV0 : 0 ≤ ∏ j, (T₀ j : ℝ) := by positivity
  have hC0 : 0 ≤ C := by positivity
  set w : ℝ := 2 * ((d : ℝ) + 1) * ℓX + 2 * ((I * m + 1 : ℕ) : ℝ) * ℓP + 2 * S * L with hw
  have hW0 : 0 ≤ wB T₀ C P K₀ := by unfold wB; positivity
  have hWle : wB T₀ C P K₀ ≤ Real.exp w := by
    unfold wB
    have h3 : (3 * X) ^ (d + 1) = Real.exp (((d : ℝ) + 1) * ℓX) := by
      rw [pow_eq_exp (by positivity)]
      push_cast
      rfl
    have hPK : P ^ K₀ = Real.exp (((I * m + 1 : ℕ) : ℝ) * ℓP) := pow_eq_exp hP0 _
    calc (∏ j, (T₀ j : ℝ)) * C * P ^ K₀ ≤ (3 * X) ^ (d + 1) * C * P ^ K₀ := by gcongr
      _ = Real.exp w := by
        rw [hCdef, h3, hPK, hw]
        simp only [← Real.exp_add]
        congr 1
        ring
  have hδ0 : 0 ≤ δ := by positivity
  -- the remaining exponent
  set N1 : ℝ := ((2 ^ (d + 1) - 1 : ℕ) : ℝ) with hN1
  have hN1' : N1 = 2 ^ (d + 1) - 1 := by
    rw [hN1, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hN10 : 0 ≤ N1 := Nat.cast_nonneg _
  set Y : ℝ := w + (L + 1) + 2 * S * L + Real.log (2 * S) + 2 * S + N1 * (w + S * L) +
    Real.log (3 * S * m ^ 2) + ((m * S : ℕ) : ℝ) * Real.log (81 * S ^ 2) with hY
  have hxi : xiB d X B I m S = ℓX + 1 + Y := rfl
  have hY0 : 0 ≤ Y := by
    have h1 : 0 ≤ Real.log (2 * S) := Real.log_nonneg (by linarith)
    have hm2 : (1 : ℝ) ≤ S * m ^ 2 := one_le_mul_of_one_le_of_one_le hS1' (one_le_pow₀ hm1)
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1'
    have h2 : 0 ≤ Real.log (3 * S * m ^ 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (81 * S ^ 2) := Real.log_nonneg (by linarith)
    have hw0 : 0 ≤ w := by positivity
    have h4 : 0 ≤ N1 * (w + S * L) := mul_nonneg hN10 (by positivity)
    have h5 : 0 ≤ ((m * S : ℕ) : ℝ) * Real.log (81 * S ^ 2) := mul_nonneg (by positivity) h3
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * S) hL0]
  have hδlt : δ < 3 * X * Real.exp (-(ℓX + 1 + Y)) := by
    rw [← hxi]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  have h3X : 3 * X * Real.exp (-(ℓX + 1 + Y)) = Real.exp (-1 - Y) := by
    rw [hℓX, show -(Real.log (3 * X) + 1 + Y) = -Real.log (3 * X) + (-1 - Y) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have he1 : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_half
  have hδ1 : δ ≤ 1 := by
    have h1 : Real.exp (-1 - Y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hpow : (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1) ≤
      Real.exp (N1 * (w + S * L)) := by
    calc (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1)
        ≤ (Real.exp w * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hWle (by positivity)) _
      _ = Real.exp (N1 * (w + S * L)) := by rw [← Real.exp_add, hN1, Real.exp_nat_mul]
  refine main_param hN hK hb (T₀ := T₀) (K₀ := K₀) (S := S) (m := m) (I := I) hT1 hS1 hm1'
    (fun j => ?_) (by omega) ?_ (P := P) (L := L) (C := C) (δ := δ) (R := R) hP1 ?_ ?_
    (by rw [hCdef]; exact mul_le_mul_of_nonneg_right hV (by positivity))
    ?_ hδ1 (by rw [hRdef]; linarith) ?_ ?_
  · -- `T₀ ≤ 2^I`
    have : (T₀ j : ℝ) ≤ 2 ^ I := le_trans (hT3 j) hI
    exact_mod_cast this
  · -- Siegel count
    have hA0 : 0 < ∏ j, Real.log (N j) := prod_pos fun j _ => hapos j
    have h1 : X ^ (d + 1) ≤ (∏ j, (T₀ j : ℝ)) * ∏ j, Real.log (N j) := by
      rw [← prod_mul_distrib]
      calc X ^ (d + 1) = ∏ _j : Fin (d + 1), X := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => hX0.le) fun j _ => hTlow j
    have h2 : (2 * (K₀ ^ d * S) : ℝ) ≤ ∏ j, (T₀ j : ℝ) := by
      have := hSieg.trans h1
      have h3 : 2 * ((I * m + 1 : ℕ) : ℝ) ^ d * S * ∏ j, Real.log (N j) =
          (2 * (K₀ ^ d * S) : ℝ) * ∏ j, Real.log (N j) := by
        rw [hK₀]
        push_cast
        ring
      rw [h3] at this
      exact le_of_mul_le_mul_right this hA0
    exact_mod_cast h2
  · -- `P`
    intro k
    have h1 := hT3 k.castSucc
    have h2 := hT3 (Fin.last d)
    have hb1 := hB (Fin.last d)
    have hb2 := hB k.castSucc
    calc |(b (Fin.last d) : ℝ)| * T₀ k.castSucc + |(b k.castSucc : ℝ)| * T₀ (Fin.last d)
        ≤ B * (3 * X) + B * (3 * X) := by gcongr
      _ = P := by rw [hPdef]; ring
  · -- `L`
    calc ∑ j, (T₀ j : ℝ) * Real.log (N j) ≤ ∑ _j : Fin (d + 1), 2 * X :=
          sum_le_sum fun j _ => hTup j
      _ = L := by simp [hLdef]; ring
  · -- `δ`
    have h1 : (T₀ (Fin.last d) : ℝ) ≤ 3 * X := hT3 _
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · -- `hi`
    have ha : (3 * (S : ℝ) / (R - (2 * S - 1))) ^ (m * S) ≤
        Real.exp (((m * S : ℕ) : ℝ) * (-2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (div_nonneg (by positivity) (by rw [hRdef]; linarith))
        (by rw [hRdef]; exact ratio_le_exp_neg_two hS1') _
    have hexp : -2 * ((m : ℝ) * S) + (w + R * (L + 1)) + N1 * (w + S * L) ≤ -1 := by
      have := hi_arith (k := 2 ^ (d + 1)) (n := (d : ℝ) + 1) (X := X) (S := S) (I := I)
        (m := m) (ℓX := ℓX) (ℓP := ℓP) hk2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        hX1 hS1' hI1' hm hS hℓX0 hℓXP
      rw [hN1', hw, hRdef, hLdef]
      push_cast
      linarith
    calc (3 * (S : ℝ) / (R - (2 * S - 1))) ^ (m * S) * (wB T₀ C P K₀ * Real.exp (R * (L + 1))) *
          (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1)
        ≤ Real.exp (((m * S : ℕ) : ℝ) * (-2)) * (Real.exp w * Real.exp (R * (L + 1))) *
          Real.exp (N1 * (w + S * L)) := by
          gcongr
      _ = Real.exp (-2 * ((m : ℝ) * S) + (w + R * (L + 1)) + N1 * (w + S * L)) := by
          simp only [← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 hexp
      _ ≤ 1 / 2 := he1.le
  · -- `hii`
    have herr : errB S L δ ≤ Real.exp (2 * S * L) * (2 * S * δ * Real.exp (2 * S)) := by
      unfold errB
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by positivity)) (by positivity)
      exact mul_le_of_le_one_right (by positivity) hδ1
    have hQ : 3 * (S : ℝ) * m ^ 2 * (3 * S * (R + 2 * S)) ^ (m * S) =
        Real.exp (Real.log (3 * S * m ^ 2)) *
          Real.exp (((m * S : ℕ) : ℝ) * Real.log (81 * S ^ 2)) := by
      rw [Real.exp_log (by positivity), ← pow_eq_exp (by positivity), hRdef]
      ring
    have hYe : Real.exp Y = Real.exp w * Real.exp (L + 1) * Real.exp (2 * S * L) * (2 * S) *
        Real.exp (2 * S) * Real.exp (N1 * (w + S * L)) * Real.exp (Real.log (3 * S * m ^ 2)) *
        Real.exp (((m * S : ℕ) : ℝ) * Real.log (81 * S ^ 2)) := by
      rw [hY]
      simp only [Real.exp_add]
      rw [Real.exp_log (by positivity)]
    calc wB T₀ C P K₀ * Real.exp (L + 1) * errB S L δ *
          (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1) *
          (3 * S * m ^ 2 * (3 * S * (R + 2 * S)) ^ (m * S))
        ≤ Real.exp w * Real.exp (L + 1) *
          (Real.exp (2 * S * L) * (2 * S * δ * Real.exp (2 * S))) *
          Real.exp (N1 * (w + S * L)) * (3 * S * m ^ 2 * (3 * S * (R + 2 * S)) ^ (m * S)) := by
          gcongr
          · unfold errB; positivity
      _ = δ * Real.exp Y := by
          rw [hQ, hYe]
          ring
      _ < 3 * X * Real.exp (-(ℓX + 1 + Y)) * Real.exp Y :=
          mul_lt_mul_of_pos_right hδlt (Real.exp_pos _)
      _ = Real.exp (-1) := by
          rw [h3X, ← Real.exp_add]
          congr 1
          ring
      _ < 1 / 2 := he1

end Multi

namespace Multi

variable {d : ℕ}

/-- The multiplicity `m = ⌈64 · 2^n · n · 2^J⌉`. -/
noncomputable def mJ (d J : ℕ) : ℕ := ⌈64 * 2 ^ (d + 1) * ((d : ℝ) + 1) * 2 ^ J⌉₊

/-- The number of nodes `S = ⌈4 · 2^n · (J + 2) · log(6B 2^J)⌉ + 1`. -/
noncomputable def sJ (d J : ℕ) (B : ℝ) : ℕ :=
  ⌈4 * 2 ^ (d + 1) * ((J + 2 : ℕ) : ℝ) * Real.log (6 * B * 2 ^ J)⌉₊ + 1

/-- **Explicit lower bound for `n` logarithms, one free integer `J`.** If
`10 (66 · 2^n n)^d 2^n (J+2)^n (J + log 6B) ∏_j log N_j ≤ 2^J` and `log N_j ≤ 2^J`, then
`|Λ| ≥ exp(-Ξ)` with `Ξ = xiB d 2^J B (J+2) m S` fully explicit (`m = mJ d J`, `S = sJ d J B`).
Such `J` always exists (the right side grows exponentially), e.g. the least one. -/
theorem explicit_bound_J {N : Fin (d + 1) → ℕ} (hN : ∀ j, 0 < N j)
    (hK : ∀ J : Finset (Fin (d + 1)), J.Nonempty → ¬ IsSquare (∏ j ∈ J, (N j : ℚ)))
    {b : Fin (d + 1) → ℤ} (hb : b (Fin.last d) ≠ 0) {B : ℝ} (hB : ∀ j, |(b j : ℝ)| ≤ B)
    {J : ℕ} (hXa : ∀ j, Real.log (N j) ≤ 2 ^ J)
    (hJ : 10 * (66 * 2 ^ (d + 1) * ((d : ℝ) + 1)) ^ d * 2 ^ (d + 1) * ((J : ℝ) + 2) ^ (d + 1) *
      (J + Real.log (6 * B)) * ∏ j, Real.log (N j) ≤ 2 ^ J) :
    Real.exp (-xiB d (2 ^ J) B (J + 2) (mJ d J) (sJ d J B)) ≤
      |∑ j, (b j : ℝ) * Real.log (N j)| := by
  have hB1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ |(b (Fin.last d) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hb
    linarith [hB (Fin.last d)]
  have hX1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
  have hk2 : (2 : ℝ) ≤ 2 ^ (d + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hlog2 := Real.log_two_lt_d9
  have hβ : 1 ≤ Real.log (6 * B) := by
    have h1 : Real.log 2 ≤ Real.log (6 * B) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have h7 : Real.log 6 ≤ Real.log (6 * B) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogX : Real.log (6 * B * 2 ^ J) ≤ J + Real.log (6 * B) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have : (J : ℝ) * Real.log 2 ≤ J := by
      have := Real.log_two_lt_d9
      nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    linarith
  have hlogX0 : 0 ≤ Real.log (6 * B * 2 ^ J) :=
    Real.log_nonneg (by nlinarith)
  set k : ℝ := 2 ^ (d + 1) with hk
  set n : ℝ := (d : ℝ) + 1 with hn
  set X : ℝ := 2 ^ J with hX
  set β : ℝ := Real.log (6 * B) with hβdef
  have hm : 64 * k * n * X ≤ (mJ d J : ℝ) := Nat.le_ceil _
  have hmup : (mJ d J : ℝ) ≤ 64 * k * n * X + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hS : 4 * k * ((J + 2 : ℕ) : ℝ) * Real.log (6 * B * X) ≤ (sJ d J B : ℝ) := by
    unfold sJ
    push_cast
    have := Nat.le_ceil (4 * k * ((J : ℝ) + 2) * Real.log (6 * B * X))
    linarith
  have hSup : (sJ d J B : ℝ) ≤ 5 * k * ((J : ℝ) + 2) * (J + β) := by
    unfold sJ
    push_cast
    have h1 := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ 4 * k * ((J : ℝ) + 2) * Real.log (6 * B * X))).le
    have h2 : 4 * k * ((J : ℝ) + 2) * Real.log (6 * B * X) ≤ 4 * k * ((J : ℝ) + 2) * (J + β) :=
      mul_le_mul_of_nonneg_left hlogX (by positivity)
    have h3 : 2 ≤ k * ((J : ℝ) + 2) * (J + β) := by
      have : 2 ≤ (J : ℝ) + 2 := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      have h4 : 4 ≤ k * ((J : ℝ) + 2) := by nlinarith
      have h5 : 1 ≤ (J : ℝ) + β := by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      nlinarith
    linarith
  have hKup : (((J + 2) * mJ d J + 1 : ℕ) : ℝ) ≤ 66 * k * n * ((J : ℝ) + 2) * X := by
    push_cast
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1 : ((J : ℝ) + 2) * (mJ d J : ℝ) ≤ ((J : ℝ) + 2) * (64 * k * n * X + 1) :=
      mul_le_mul_of_nonneg_left hmup (by positivity)
    have h2 : 2 ≤ k * n * X := by
      have : 2 ≤ k * n := by nlinarith
      nlinarith
    have h3 : (J : ℝ) + 3 ≤ 2 * (k * n * X) * ((J : ℝ) + 2) := by nlinarith
    nlinarith
  refine explicit_bound hN hK hb hB hX1 hXa (I := J + 2) (m := mJ d J) (S := sJ d J B)
    (by omega) ?_ (by unfold sJ; omega) hm (by push_cast at hS ⊢; linarith) ?_
  · rw [hX, pow_add]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]
  · -- Siegel
    have hA0 : 0 ≤ ∏ j, Real.log (N j) := prod_nonneg fun j _ =>
      Real.log_nonneg (Nat.one_le_cast.mpr (hN j))
    have hK0 : (0 : ℝ) ≤ (((J + 2) * mJ d J + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow : (((J + 2) * mJ d J + 1 : ℕ) : ℝ) ^ d ≤
        (66 * k * n) ^ d * ((J : ℝ) + 2) ^ d * X ^ d := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ hK0 (by linarith) _
    calc 2 * (((J + 2) * mJ d J + 1 : ℕ) : ℝ) ^ d * (sJ d J B : ℝ) * ∏ j, Real.log (N j)
        ≤ 2 * ((66 * k * n) ^ d * ((J : ℝ) + 2) ^ d * X ^ d) *
          (5 * k * ((J : ℝ) + 2) * (J + β)) * ∏ j, Real.log (N j) := by
          gcongr
      _ = (10 * (66 * k * n) ^ d * k * ((J : ℝ) + 2) ^ (d + 1) * (J + β) *
          ∏ j, Real.log (N j)) * X ^ d := by ring
      _ ≤ X * X ^ d := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = X ^ (d + 1) := by ring

end Multi
