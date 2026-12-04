/-
Released under Apache 2.0 license.
-/
import BakerLean.Laurent.TwoThree

/-!
# `2^x - 3^y = c`: the reduction step

`Laurent.two_pow_sub_three_pow_bound` (the Baker step) gives `y < 10^10` for every solution of
`2^x - 3^y = c` with `0 < |c| ≤ 10^6`. Here we bring this down to `y ≤ 36`
(`Laurent.two_pow_sub_three_pow_small`), which is small enough to finish particular equations by
direct computation (`Laurent.two_pow_sub_three_pow_eq_five`, and the cases
`c = 1, -1, 7, 13`). Each of these `c` has exactly two solutions.

The reduction is the homogeneous case of the Baker–Davenport method. Let `p/q` be the convergent
`103768467013 / 65470613321` of `log 3 / log 2`; then `q > 10^10` and
`|p log 2 - q log 3| < 10^-11`. For `Λ = x log 2 - y log 3` put `n = q x - p y ∈ ℤ`. Then
`n log 2 = q Λ - y (p log 2 - q log 3)`, so
* if `n ≠ 0`: `log 2 ≤ q |Λ| + 10^10 · 10^-11`, which forces `3^y` to be small;
* if `n = 0`: `q ∣ y` since `gcd(p, q) = 1`, so `y = 0` or `y ≥ q > 10^10`.

The bound on `|p log 2 - q log 3|` is certified with the series of `log (3/4)` and `log (9/8)`
(`Real.abs_log_sub_add_sum_range_le`), using `p log 2 - q log 3 = (3q - 2p) log (3/4) +
(p - 2q) log (9/8)`.
-/

open Real Finset

namespace Laurent

/-- `log (3/4)` to 32 digits. -/
lemma log_three_fourths_bounds :
    -(28768207245178092743921899932135 / 10 ^ 32 : ℝ) - 1 / 10 ^ 24 ≤ Real.log (3 / 4) ∧
      Real.log (3 / 4) ≤ -(28768207245178092743921899932134 / 10 ^ 32 : ℝ) + 1 / 10 ^ 24 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 4) (by norm_num [abs_of_pos]) 40
  have e : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [e] at h
  have hs1 : (28768207245178092743921899932134 / 10 ^ 32 : ℝ) ≤
      ∑ i ∈ range 40, (1 / 4 : ℝ) ^ (i + 1) / (i + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hs2 : ∑ i ∈ range 40, (1 / 4 : ℝ) ^ (i + 1) / (i + 1) ≤
      28768207245178092743921899932135 / 10 ^ 32 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hr : |(1 / 4 : ℝ)| ^ (40 + 1) / (1 - |(1 / 4 : ℝ)|) ≤ 1 / 10 ^ 24 := by
    norm_num [abs_of_pos]
  have := abs_le.mp (h.trans hr)
  constructor <;> linarith [this.1, this.2]

/-- `log (9/8)` to 32 digits. -/
lemma log_nine_eighths_bounds :
    (11778303565638345453879411111808 / 10 ^ 32 : ℝ) - 1 / 10 ^ 24 ≤ Real.log (9 / 8) ∧
      Real.log (9 / 8) ≤ (11778303565638345453879411111809 / 10 ^ 32 : ℝ) + 1 / 10 ^ 24 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -1 / 8) (by norm_num [abs_of_pos]) 27
  have e : (1 : ℝ) - -1 / 8 = 9 / 8 := by norm_num
  rw [e] at h
  have hs1 : -(11778303565638345453879411111809 / 10 ^ 32 : ℝ) ≤
      ∑ i ∈ range 27, (-1 / 8 : ℝ) ^ (i + 1) / (i + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hs2 : ∑ i ∈ range 27, (-1 / 8 : ℝ) ^ (i + 1) / (i + 1) ≤
      -(11778303565638345453879411111808 / 10 ^ 32) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hr : |(-1 / 8 : ℝ)| ^ (27 + 1) / (1 - |(-1 / 8 : ℝ)|) ≤ 1 / 10 ^ 24 := by
    norm_num [abs_of_pos]
  have := abs_le.mp (h.trans hr)
  constructor <;> linarith [this.1, this.2]

/-- The convergent `103768467013 / 65470613321` of `log 3 / log 2` is very good:
`|p log 2 - q log 3| < 10^-11`. -/
lemma abs_convergent_sub_lt :
    |(103768467013 : ℝ) * Real.log 2 - 65470613321 * Real.log 3| < 1 / 10 ^ 11 := by
  have hA : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]; push_cast; ring
  have hB : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
  have e : (103768467013 : ℝ) * Real.log 2 - 65470613321 * Real.log 3 =
      -11125094063 * Real.log (3 / 4) - 27172759629 * Real.log (9 / 8) := by
    rw [hA, hB]; ring
  obtain ⟨a1, a2⟩ := log_three_fourths_bounds
  obtain ⟨b1, b2⟩ := log_nine_eighths_bounds
  rw [e, abs_lt]
  constructor <;> nlinarith

/-- `|x log 2 - y log 3| ≤ 2·10^6 / 3^y` for a solution of `2^x - 3^y = c` with `|c| ≤ 10^6`
and `y ≥ 14`. -/
lemma abs_linearForm_le_of_eq (x y : ℕ) (c : ℤ) (hc : |c| ≤ 10 ^ 6) (hy : 14 ≤ y)
    (h : (2 : ℤ) ^ x - 3 ^ y = c) :
    |(x : ℝ) * Real.log 2 - y * Real.log 3| ≤ 2 * 10 ^ 6 / 3 ^ y := by
  have h3y : (0 : ℝ) < 3 ^ y := by positivity
  have hcR : (|c| : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hc
  have hEq : (2 : ℝ) ^ x = 3 ^ y + c := by
    have : ((2 ^ x : ℤ) : ℝ) = ((3 ^ y + c : ℤ) : ℝ) := by rw [← h]; push_cast; ring
    push_cast at this; exact this
  set t : ℝ := c / 3 ^ y with ht
  have h3big : (2 * 10 ^ 6 : ℝ) ≤ 3 ^ y := by
    have : (2 * 10 ^ 6 : ℝ) ≤ 3 ^ 14 := by norm_num
    exact this.trans (pow_le_pow_right₀ (by norm_num) hy)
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
  rw [hΛr]
  refine (abs_log_one_add_le hthalf).trans ?_
  have := mul_le_mul_of_nonneg_left hta (by norm_num : (0 : ℝ) ≤ 2)
  linarith [show 2 * (10 ^ 6 / 3 ^ y) = (2 * 10 ^ 6 : ℝ) / 3 ^ y by ring]

/-- **The reduction step.** If `|x log 2 - y log 3| ≤ 2·10^6 / 3^y` and `y < 10^10`, then
`y ≤ 36`. -/
lemma le_thirtysix_of_abs_linearForm_le (x y : ℕ) (hy : y < 10 ^ 10)
    (hΛ : |(x : ℝ) * Real.log 2 - y * Real.log 3| ≤ 2 * 10 ^ 6 / 3 ^ y) : y ≤ 36 := by
  by_contra h37
  push Not at h37
  set n : ℤ := 65470613321 * x - 103768467013 * y with hn
  by_cases hn0 : n = 0
  · -- `q x = p y` with `gcd(p, q) = 1` forces `q ∣ y`
    have hxy : 65470613321 * x = 103768467013 * y := by
      have : (65470613321 * x : ℤ) = 103768467013 * y := by rw [hn] at hn0; linarith
      exact_mod_cast this
    have hcop : Nat.Coprime 65470613321 103768467013 := by
      rw [Nat.coprime_iff_gcd_eq_one]; rfl
    have hdvd : 65470613321 ∣ y * 103768467013 := by
      rw [mul_comm y, ← hxy]; exact Nat.dvd_mul_right _ _
    have hq := Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le 36) h37)
      (hcop.dvd_of_dvd_mul_right hdvd)
    have h10 : (10 : ℕ) ^ 10 < 65470613321 := by norm_num
    exact absurd (hy.trans h10) (not_lt.mpr hq)
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
      exact_mod_cast this
    have hid : (n : ℝ) * Real.log 2 = 65470613321 * ((x : ℝ) * Real.log 2 - y * Real.log 3) -
        y * ((103768467013 : ℝ) * Real.log 2 - 65470613321 * Real.log 3) := by
      rw [hn]; push_cast; ring
    have hδ := abs_convergent_sub_lt
    have hyR : (y : ℝ) ≤ 10 ^ 10 := by exact_mod_cast hy.le
    have h3 : (3 : ℝ) ^ 37 ≤ 3 ^ y := pow_le_pow_right₀ (by norm_num) h37
    have hΛ' : |(x : ℝ) * Real.log 2 - y * Real.log 3| ≤ 2 * 10 ^ 6 / 3 ^ 37 :=
      hΛ.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h3)
    have hlog2 := Real.log_two_gt_d9
    have habs : |(n : ℝ) * Real.log 2| ≤ 65470613321 * (2 * 10 ^ 6 / 3 ^ 37) +
        10 ^ 10 * (1 / 10 ^ 11) := by
      rw [hid]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65470613321),
        Nat.abs_cast]
      gcongr
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.log 2)] at habs
    have : Real.log 2 ≤ |(n : ℝ)| * Real.log 2 := le_mul_of_one_le_left (by linarith) hn1
    norm_num at habs
    linarith

/-- **`2^x - 3^y = c`, after reduction.** If `2^x - 3^y = c` with `c ≠ 0` and `|c| ≤ 10^6`,
then `y ≤ 36` and `x ≤ 57`. -/
theorem two_pow_sub_three_pow_small (x y : ℕ) (c : ℤ) (hc0 : c ≠ 0) (hc : |c| ≤ 10 ^ 6)
    (h : (2 : ℤ) ^ x - 3 ^ y = c) : y ≤ 36 ∧ x ≤ 57 := by
  have hy : y ≤ 36 := by
    rcases lt_or_ge y 14 with hy | hy
    · omega
    exact le_thirtysix_of_abs_linearForm_le x y (two_pow_sub_three_pow_bound x y c hc0 hc h)
      (abs_linearForm_le_of_eq x y c hc hy h)
  refine ⟨hy, ?_⟩
  by_contra hx
  push Not at hx
  have h1 : (2 : ℤ) ^ 58 ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hx
  have h2 : (3 : ℤ) ^ y ≤ 3 ^ 36 := pow_le_pow_right₀ (by norm_num) hy
  have hc' : c ≤ 10 ^ 6 := (le_abs_self c).trans hc
  norm_num at h1 h2
  omega

/-- All solutions of `2^x - 3^y = c` for some small `c`, by checking `y ≤ 36`, `x ≤ 57`. -/
lemma solutions_of_small {c : ℤ} (hc0 : c ≠ 0) (hc : |c| ≤ 10 ^ 6) {S : Finset (ℕ × ℕ)}
    (hS : ∀ x < 58, ∀ y < 37, (2 : ℤ) ^ x - 3 ^ y = c → (x, y) ∈ S) (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = c ↔ (x, y) ∈ S ∧ (2 : ℤ) ^ x - 3 ^ y = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.2⟩
  obtain ⟨hy, hx⟩ := two_pow_sub_three_pow_small x y c hc0 hc h
  exact ⟨hS x (by omega) y (by omega) h, h⟩

/-- `2^x - 3^y = 5` exactly for `(x, y) = (3, 1), (5, 3)`. -/
theorem two_pow_sub_three_pow_eq_five (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = 5 ↔ (x, y) = (3, 1) ∨ (x, y) = (5, 3) := by
  rw [solutions_of_small (S := {(3, 1), (5, 3)}) (by norm_num) (by norm_num) (by decide)]
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- `2^x - 3^y = 1` exactly for `(x, y) = (1, 0), (2, 1)`. -/
theorem two_pow_sub_three_pow_eq_one (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = 1 ↔ (x, y) = (1, 0) ∨ (x, y) = (2, 1) := by
  rw [solutions_of_small (S := {(1, 0), (2, 1)}) (by norm_num) (by norm_num) (by decide)]
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- `2^x - 3^y = -1` exactly for `(x, y) = (1, 1), (3, 2)`. -/
theorem two_pow_sub_three_pow_eq_neg_one (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = -1 ↔ (x, y) = (1, 1) ∨ (x, y) = (3, 2) := by
  rw [solutions_of_small (S := {(1, 1), (3, 2)}) (by norm_num) (by norm_num) (by decide)]
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- `2^x - 3^y = 7` exactly for `(x, y) = (3, 0), (4, 2)`. -/
theorem two_pow_sub_three_pow_eq_seven (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = 7 ↔ (x, y) = (3, 0) ∨ (x, y) = (4, 2) := by
  rw [solutions_of_small (S := {(3, 0), (4, 2)}) (by norm_num) (by norm_num) (by decide)]
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

/-- `2^x - 3^y = 13` exactly for `(x, y) = (4, 1), (8, 5)`. -/
theorem two_pow_sub_three_pow_eq_thirteen (x y : ℕ) :
    (2 : ℤ) ^ x - 3 ^ y = 13 ↔ (x, y) = (4, 1) ∨ (x, y) = (8, 5) := by
  rw [solutions_of_small (S := {(4, 1), (8, 5)}) (by norm_num) (by norm_num) (by decide)]
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

end Laurent
