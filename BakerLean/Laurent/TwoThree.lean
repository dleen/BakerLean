/-
Released under Apache 2.0 license.
-/
import BakerLean.Laurent.General
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An application: `2^x - 3^y = c` has no solution with `y ≥ 10^10`

`Laurent.two_pow_sub_three_pow_bound`: if `x, y ∈ ℕ` and `c ∈ ℤ` satisfy `2^x - 3^y = c` with
`0 < |c| ≤ 10^6`, then `y < 10^10` (and hence `x < 2·10^10`).

This is the first ("Baker") step of solving such an equation: `Λ = x log 2 - y log 3` is tiny
because `2^x / 3^y = 1 + c / 3^y`, while `Laurent.linearForm_lower_bound_effective'` (over `ℚ`)
says `|Λ|` cannot be that small once `y` is large. The second step, reducing `10^10` to the
actual solutions, is in `BakerLean.Laurent.TwoThreeReduce`.
-/

open Real NumberField Height

namespace Laurent

/-- The height of a positive integer in a number field of degree `D` is at most `n ^ D`. -/
lemma mulHeight₁_natCast_le {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n) :
    mulHeight₁ (n : K) ≤ (n : ℝ) ^ Module.finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have hfin : ∏ᶠ v : FinitePlace K, max (v (n : K)) 1 = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    have hv : IsNonarchimedean v.val := fun x y ↦ FinitePlace.add_le v x y
    exact max_eq_right (hv.apply_natCast_le_one (by simp) (by simp))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinf : ∀ v : InfinitePlace K, max (v (n : K)) 1 ^ v.mult = (n : ℝ) ^ v.mult := by
    intro v
    rw [InfinitePlace.map_natCast, max_eq_left hn']
  rw [hfin, mul_one, Finset.prod_congr rfl (fun v _ ↦ hinf v), Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq]

/-- `3^n + n ≤ 4^n`. -/
lemma three_pow_add_le_four_pow (n : ℕ) : 3 ^ n + n ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

/-- `|log (1 + t)| ≤ 2 |t|` for `|t| ≤ 1/2`. -/
lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1 : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := abs_le.mp ht
  have hpos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlo : -Real.log (1 + t) ≤ -t / (1 + t) := by
    rw [← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have e : (1 + t)⁻¹ - 1 = -t / (1 + t) := by field_simp; ring
    linarith
  have hlo' : -t / (1 + t) ≤ 2 * |t| := by
    rw [div_le_iff₀ hpos]
    have := neg_abs_le t
    have := le_abs_self t
    nlinarith [abs_nonneg t]
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg t, le_abs_self t, neg_abs_le t]

/-- The real inequality that finishes the argument. -/
lemma final_ineq {y G : ℝ} (hy : 10 ^ 10 ≤ y)
    (hG : G ≤ 6090 * (4 + 2 * Real.log (27060 * y)) ^ 2 +
      27060 * (4 + 2 * Real.log (27060 * y)) + 2) :
    G + Real.log (2 * 10 ^ 6) < y * Real.log 3 := by
  have hy0 : 0 < y := by linarith
  set v := y ^ (1 / 8 : ℝ) with hv
  have hv8 : v ^ 8 = y := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hv0 : 0 ≤ v := Real.rpow_nonneg hy0.le _
  have hv17 : 17 ≤ v := by
    by_contra h
    push Not at h
    have : v ^ 8 < 17 ^ 8 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv8] at this
    norm_num at this
    linarith
  -- logarithms
  have hlog2 := Real.log_two_lt_d9
  have hl27 : Real.log 27060 ≤ 21 / 2 := by
    have : Real.log 27060 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hly : Real.log y ≤ 8 * v := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← hv] at this
    linarith
  have hlog : Real.log (27060 * y) ≤ 21 / 2 + 8 * v := by
    rw [Real.log_mul (by norm_num) hy0.ne']; linarith
  have hlog0 : 0 ≤ Real.log (27060 * y) := Real.log_nonneg (by nlinarith)
  set w := 4 + 2 * Real.log (27060 * y) with hw
  have hw0 : 0 ≤ w := by linarith
  have hwv : w ≤ 35 / 2 * v := by linarith
  have hw2 : w ^ 2 ≤ (35 / 2 * v) ^ 2 := pow_le_pow_left₀ hw0 hwv 2
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hl2e6 : Real.log (2 * 10 ^ 6) ≤ 15 := by
    have : Real.log (2 * 10 ^ 6) ≤ Real.log (2 ^ 21) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hv6 : (17 : ℝ) ^ 6 ≤ v ^ 6 := pow_le_pow_left₀ (by norm_num) hv17 6
  have hy8 : y = v ^ 6 * v ^ 2 := by rw [← hv8]; ring
  have hyl : y ≤ y * Real.log 3 := le_mul_of_one_le_right hy0.le hl3
  have hv2 : 17 * v ≤ v ^ 2 := by nlinarith
  have hbig : (17 : ℝ) ^ 6 * v ^ 2 ≤ y := by
    rw [hy8]; exact mul_le_mul_of_nonneg_right hv6 (by positivity)
  nlinarith

/-- **`2^x - 3^y = c`, the Baker step.** If `2^x - 3^y = c` with `c ≠ 0` and `|c| ≤ 10^6`,
then `y < 10^10`. -/
theorem two_pow_sub_three_pow_bound (x y : ℕ) (c : ℤ) (hc0 : c ≠ 0) (hc : |c| ≤ 10 ^ 6)
    (h : (2 : ℤ) ^ x - 3 ^ y = c) : y < 10 ^ 10 := by
  by_contra hy
  push Not at hy
  have hyR : (10 : ℝ) ^ 10 ≤ y := by exact_mod_cast hy
  -- `x < 2 y`
  have hx : x < 2 * y := by
    have h4 := three_pow_add_le_four_pow y
    have hc' : c ≤ 10 ^ 6 := (le_abs_self c).trans hc
    have : (2 : ℤ) ^ x < 2 ^ (2 * y) := by
      rw [pow_mul]
      have : ((3 ^ y + y : ℕ) : ℤ) ≤ ((4 ^ y : ℕ) : ℤ) := by exact_mod_cast h4
      push_cast at this
      norm_num
      omega
    exact (pow_lt_pow_iff_right₀ (by norm_num)).mp this
  -- the linear form
  have h3y : (0 : ℝ) < 3 ^ y := by positivity
  have hcR : (|c| : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hc
  have hEq : (2 : ℝ) ^ x = 3 ^ y + c := by
    have : ((2 ^ x : ℤ) : ℝ) = ((3 ^ y + c : ℤ) : ℝ) := by rw [← h]; push_cast; ring
    push_cast at this; exact this
  set t : ℝ := c / 3 ^ y with ht
  have h3big : (2 * 10 ^ 6 : ℝ) ≤ 3 ^ y := by
    have : (2 * 10 ^ 6 : ℝ) ≤ 3 ^ 14 := by norm_num
    refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
    have : (14 : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hta : |t| ≤ 10 ^ 6 / 3 ^ y := by
    rw [ht, abs_div, abs_of_pos h3y]
    exact div_le_div_of_nonneg_right hcR h3y.le
  have hthalf : |t| ≤ 1 / 2 := by
    refine hta.trans ?_
    rw [div_le_iff₀ h3y]; linarith
  have hΛr : (x : ℝ) * Real.log 2 - y * Real.log 3 = Real.log (1 + t) := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) h3y.ne', hEq]
    congr 1
    rw [ht]; field_simp
  have hupper : |(x : ℝ) * Real.log 2 - y * Real.log 3| ≤ 2 * 10 ^ 6 / 3 ^ y := by
    rw [hΛr]
    refine (abs_log_one_add_le hthalf).trans ?_
    have := mul_le_mul_of_nonneg_left hta (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (10 ^ 6 / 3 ^ y) = (2 * 10 ^ 6 : ℝ) / 3 ^ y by ring]
  -- the lower bound from Baker's method over `ℚ`
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  have hl₁ : Complex.exp (Real.log 3 : ℂ) = w₀.embedding (3 : ℚ) := by
    rw [map_ofNat, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hl₂ : Complex.exp (Real.log 2 : ℂ) = w₀.embedding (2 : ℚ) := by
    rw [map_ofNat, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hD : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num); linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hlog3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hH : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 → Real.log (mulHeight₁ (n : ℚ)) ≤ 2 := by
    intro n hn hn3
    have h1 := mulHeight₁_natCast_le (K := ℚ) n hn
    rw [hD, pow_one] at h1
    have : Real.log (mulHeight₁ (n : ℚ)) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (h1.trans hn3)
    linarith
  have hH₁ : Real.log (mulHeight₁ (3 : ℚ)) ≤ 3 := by
    have := hH 3 (by norm_num) (by norm_num); push_cast at this; linarith
  have hH₂ : Real.log (mulHeight₁ (2 : ℚ)) ≤ 2 := by
    have := hH 2 (by norm_num) (by norm_num); push_cast at this; linarith
  have hroot : ∀ (a : ℚ), 1 < a → ∀ n : ℕ, 0 < n → a ^ n ≠ 1 :=
    fun a ha n hn ↦ (one_lt_pow₀ ha hn.ne').ne'
  have hΛ : ((x : ℕ) : ℂ) * (Real.log 2 : ℂ) - ((y : ℕ) : ℂ) * (Real.log 3 : ℂ) ≠ 0 := by
    intro h0
    have h0' : (x : ℝ) * Real.log 2 - y * Real.log 3 = 0 := by exact_mod_cast h0
    rw [hΛr] at h0'
    have h1t : 1 + t = 1 := by
      have := Real.eq_one_of_pos_of_log_eq_zero (by linarith [(abs_le.mp hthalf).1]) h0'
      exact this
    have : t = 0 := by linarith
    rw [ht, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact hc0 (by exact_mod_cast h1)
    · exact h3y.ne' h1
  have hnorm1 : ‖(Real.log 3 : ℂ)‖ + 1 ≤ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog3']; linarith
  have hnorm2 : ‖(Real.log 2 : ℂ)‖ + 1 ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog2']; linarith
  have key := linearForm_lower_bound_effective' y x (3 : ℚ) 2 (by norm_num) (by norm_num)
    (hroot 3 (by norm_num)) (hroot 2 (by norm_num)) w₀ (Real.log 3) (Real.log 2) hl₁ hl₂
    (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 2) hH₁ hH₂ hnorm1 hnorm2 rfl hΛ
  rw [hD] at key
  -- `‖Λ‖` is the real absolute value
  have hΛeq : ‖((x : ℕ) : ℂ) * (Real.log 2 : ℂ) - ((y : ℕ) : ℂ) * (Real.log 3 : ℂ)‖ =
      |(x : ℝ) * Real.log 2 - y * Real.log 3| := by
    have : ((x : ℕ) : ℂ) * (Real.log 2 : ℂ) - ((y : ℕ) : ℂ) * (Real.log 3 : ℂ) =
        (((x : ℝ) * Real.log 2 - y * Real.log 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [hΛeq] at key
  -- size of `E`
  set E := 2 * Real.log (2255 * ((1 : ℕ) : ℝ) * 3 * 2 * (↑(max y x) + 1)) with hE
  have hmax : ((max y x : ℕ) : ℝ) + 1 ≤ 2 * y := by
    have : max y x + 1 ≤ 2 * y := by omega
    exact_mod_cast this
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : (1 : ℝ) ≤ 2255 * ((1 : ℕ) : ℝ) * 3 * 2 * (↑(max y x) + 1) := by
      have : (0 : ℝ) ≤ ((max y x : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_one]; nlinarith
    have := Real.log_nonneg this; linarith
  have hEle : E ≤ 2 * Real.log (27060 * y) := by
    rw [hE]
    have : 2255 * ((1 : ℕ) : ℝ) * 3 * 2 * (↑(max y x) + 1) ≤ 27060 * y := by
      simp only [Nat.cast_one]; nlinarith
    have hpos : 0 < 2255 * ((1 : ℕ) : ℝ) * 3 * 2 * (↑(max y x) + 1) := by positivity
    have := Real.log_le_log hpos this
    linarith
  have hG : 1015 * (4 + 1 * E) ^ 2 * 3 * 2 + 2 * (451 * (4 + 1 * E) * 3 * 2) * (3 + 2) + 1 + 1 ≤
      6090 * (4 + 2 * Real.log (27060 * y)) ^ 2 + 27060 * (4 + 2 * Real.log (27060 * y)) + 2 := by
    have h1 : (4 + E) ^ 2 ≤ (4 + 2 * Real.log (27060 * y)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hfin := final_ineq hyR hG
  -- combine
  have hcomb : Real.exp (-(1015 * (4 + 1 * E) ^ 2 * 3 * 2 +
      2 * (451 * (4 + 1 * E) * 3 * 2) * (3 + 2) + 1 + 1)) ≤ 2 * 10 ^ 6 / 3 ^ y := by
    simp only [Nat.cast_one] at key
    exact key.trans hupper
  have hlogc := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_div (by norm_num) h3y.ne', Real.log_pow] at hlogc
  linarith
