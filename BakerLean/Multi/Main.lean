/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Params
import BakerLean.Multi.Siegel

/-!
# The main theorem with free parameters

Let `N_0, …, N_d` be positive integers no nonempty subproduct of which is a square,
`b_0, …, b_d` integers with `b_d ≠ 0`, and `Λ = ∑_j b_j log N_j`.

`Multi.main_param`: for parameters `T₀` (box), `K₀` (order), `S` (number of nodes), `m`
(multiplicity lost per stage), `I` (number of stages), `R` (radius) and bounds `P, L, C, δ`
satisfying

* `2 K₀^d S ≤ ∏_j T₀_j` (Siegel), `T₀_j ≤ 2^I`, `I m < K₀` (enough order for `I` stages),
* `|b_d| T₀_k + |b_k| T₀_d ≤ P`, `∑_j T₀_j log N_j ≤ L`, `|box T₀| P^{K₀} e^{2SL} ≤ C`,
  `T₀_d |Λ| ≤ δ ≤ 1`, `2S ≤ R`,
* the two inequalities `hi` (independent of `Λ`) and `hii` (`δ` small) of
  `Multi.stage_of_bounds`, with `W = |box T₀| C P^{K₀}` and `Θ = L + 1`,

we get `False`. So if `hi` holds, `hii` must fail: this is a lower bound for `|Λ|` (and in
particular `Λ ≠ 0`).

The auxiliary data: `p_{t,k} = b_d t_k - b_k t_d` (`Multi.linMat`), `v_k = log N_k / b_d`
(`Multi.linVec`), so that `θ_t = ⟨t, ℓ⟩ - t_d Λ / b_d` (`Multi.theta_linMat`).
-/

open Finset

namespace Multi

variable {d : ℕ}

/-- `p_{t,k} = b_d t_k - b_k t_d`. -/
def linMat (b : Fin (d + 1) → ℤ) : Matrix (Fin d) (Fin (d + 1)) ℤ := fun k j =>
  (if j = k.castSucc then b (Fin.last d) else 0) - (if j = Fin.last d then b k.castSucc else 0)

lemma pvec_linMat (b : Fin (d + 1) → ℤ) (t : Fin (d + 1) → ℕ) (k : Fin d) :
    pvec (linMat b) t k = b (Fin.last d) * t k.castSucc - b k.castSucc * t (Fin.last d) := by
  simp only [pvec, linMat, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true]

/-- `v_k = log N_k / b_d`. -/
noncomputable def linVec (N : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ) : Fin d → ℝ :=
  fun k => Real.log (N k.castSucc) / b (Fin.last d)

lemma theta_linMat (N : Fin (d + 1) → ℕ) {b : Fin (d + 1) → ℤ} (hb : b (Fin.last d) ≠ 0)
    (t : Fin (d + 1) → ℕ) :
    theta (linMat b) (linVec N b) t = ∑ j, (t j : ℝ) * Real.log (N j) -
      t (Fin.last d) * (∑ j, (b j : ℝ) * Real.log (N j)) / b (Fin.last d) := by
  have hb' : (b (Fin.last d) : ℝ) ≠ 0 := by exact_mod_cast hb
  have h1 : theta (linMat b) (linVec N b) t = ∑ k : Fin d, (t k.castSucc : ℝ) *
      Real.log (N k.castSucc) - t (Fin.last d) / b (Fin.last d) *
        ∑ k : Fin d, (b k.castSucc : ℝ) * Real.log (N k.castSucc) := by
    simp only [theta, pvec_linMat, linVec]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    field_simp
  rw [h1, Fin.sum_univ_castSucc (f := fun j => (t j : ℝ) * Real.log (N j)),
    Fin.sum_univ_castSucc (f := fun j => (b j : ℝ) * Real.log (N j))]
  field_simp
  ring

lemma halve_iter_le (T₀ : Fin (d + 1) → ℕ) : ∀ i j, (halve^[i] T₀) j ≤ T₀ j := by
  intro i
  induction i with
  | zero => intro j; simp
  | succ i ih =>
    intro j
    rw [Function.iterate_succ_apply']
    have := ih j
    simp only [halve]
    omega

/-- **The main theorem, with free parameters.** -/
theorem main_param {N : Fin (d + 1) → ℕ} (hN : ∀ j, 0 < N j)
    (hK : ∀ J : Finset (Fin (d + 1)), J.Nonempty → ¬ IsSquare (∏ j ∈ J, (N j : ℚ)))
    {b : Fin (d + 1) → ℤ} (hb : b (Fin.last d) ≠ 0) {T₀ : Fin (d + 1) → ℕ}
    (hT₀ : ∀ j, 1 ≤ T₀ j) {K₀ S m I : ℕ} (hS : 1 ≤ S) (hm : 1 ≤ m) (hI : ∀ j, T₀ j ≤ 2 ^ I)
    (hKI : I * m < K₀) (hcount : 2 * (K₀ ^ d * S) ≤ ∏ j, T₀ j) {P L C δ R : ℝ} (hP1 : 1 ≤ P)
    (hP : ∀ k : Fin d, |(b (Fin.last d) : ℝ)| * T₀ k.castSucc +
      |(b k.castSucc : ℝ)| * T₀ (Fin.last d) ≤ P)
    (hL : ∑ j, (T₀ j : ℝ) * Real.log (N j) ≤ L)
    (hC : (∏ j, (T₀ j : ℝ)) * (P ^ K₀ * Real.exp (2 * S * L)) ≤ C)
    (hδ : (T₀ (Fin.last d) : ℝ) * |∑ j, (b j : ℝ) * Real.log (N j)| ≤ δ) (hδ1 : δ ≤ 1)
    (hR : 2 * (S : ℝ) ≤ R)
    (hi : (3 * S / (R - (2 * S - 1))) ^ (m * S) * (wB T₀ C P K₀ * Real.exp (R * (L + 1))) *
      (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1) ≤ 1 / 2)
    (hii : wB T₀ C P K₀ * Real.exp (L + 1) * errB S L δ *
      (wB T₀ C P K₀ * Real.exp (S * L)) ^ (2 ^ (d + 1) - 1) *
      (3 * S * m ^ 2 * (3 * S * (R + 2 * S)) ^ (m * S)) < 1 / 2) : False := by
  -- basic facts
  have hlog : ∀ j, 0 ≤ Real.log (N j) := fun j => Real.log_nonneg (Nat.one_le_cast.mpr (hN j))
  have hℓ0 : ∀ t : Fin (d + 1) → ℕ, 0 ≤ ∑ j, (t j : ℝ) * Real.log (N j) := fun t =>
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hlog j)
  have hℓL : ∀ t ∈ box T₀, ∑ j, (t j : ℝ) * Real.log (N j) ≤ L := fun t ht =>
    le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_box.1 ht j).le) (hlog j)) hL
  have hL0 : 0 ≤ L := le_trans (hℓ0 T₀) hL
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hV1 : (1 : ℝ) ≤ ∏ j, (T₀ j : ℝ) := by
    calc (1 : ℝ) = ∏ _j : Fin (d + 1), (1 : ℝ) := by simp
      _ ≤ ∏ j, (T₀ j : ℝ) :=
        prod_le_prod (fun _ _ => zero_le_one) fun j _ => by exact_mod_cast hT₀ j
  have hC1 : 1 ≤ C := by
    refine le_trans ?_ hC
    have : 1 ≤ P ^ K₀ * Real.exp (2 * S * L) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (Real.one_le_exp (by positivity))
    nlinarith
  have hW1 : 1 ≤ wB T₀ C P K₀ := by
    unfold wB
    have := one_le_pow₀ (n := K₀) hP1
    have h2 : 1 ≤ (∏ j, (T₀ j : ℝ)) * C := one_le_mul_of_one_le_of_one_le hV1 hC1
    nlinarith
  have hb1 : (1 : ℝ) ≤ |(b (Fin.last d) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  -- the auxiliary data
  set A := linMat b with hA
  set v := linVec N b with hv
  have hPt : ∀ t ∈ box T₀, ∀ k, |(pvec A t k : ℝ)| ≤ P := by
    intro t ht k
    rw [hA, pvec_linMat]
    push_cast
    refine le_trans (abs_sub _ _) (le_trans ?_ (hP k))
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have h1 : (t k.castSucc : ℝ) ≤ T₀ k.castSucc := by exact_mod_cast (mem_box.1 ht _).le
    have h2 : (t (Fin.last d) : ℝ) ≤ T₀ (Fin.last d) := by exact_mod_cast (mem_box.1 ht _).le
    gcongr
  have hδt : ∀ t ∈ box T₀, |theta A v t - ∑ j, (t j : ℝ) * Real.log (N j)| ≤ δ := by
    intro t ht
    rw [hA, hv, theta_linMat N hb, sub_sub_cancel_left, abs_neg, abs_div, abs_mul, Nat.abs_cast]
    refine le_trans ?_ hδ
    rw [div_le_iff₀ (by linarith)]
    have h2 : (t (Fin.last d) : ℝ) ≤ T₀ (Fin.last d) := by exact_mod_cast (mem_box.1 ht _).le
    have h3 : 0 ≤ |∑ j, (b j : ℝ) * Real.log (N j)| := abs_nonneg _
    calc (t (Fin.last d) : ℝ) * |∑ j, (b j : ℝ) * Real.log (N j)|
        ≤ T₀ (Fin.last d) * |∑ j, (b j : ℝ) * Real.log (N j)| :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = T₀ (Fin.last d) * |∑ j, (b j : ℝ) * Real.log (N j)| * 1 := (mul_one _).symm
      _ ≤ T₀ (Fin.last d) * |∑ j, (b j : ℝ) * Real.log (N j)| * |(b (Fin.last d) : ℝ)| :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hΘ : ∀ t ∈ box T₀, |theta A v t| ≤ L + 1 := by
    intro t ht
    have h1 := hδt t ht
    have h2 := hℓL t ht
    have h3 := hℓ0 t
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  -- Siegel
  have hK₀ : 0 < K₀ := by
    rcases Nat.eq_zero_or_pos (I * m) with h | h <;> omega
  obtain ⟨c₀, hc₀C, hc₀s, ⟨t₀, ht₀⟩, hc₀V⟩ := siegel_base A N T₀ hK₀ hS
    (H := P ^ K₀ * Real.exp (2 * S * L))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (Real.one_le_exp (by positivity)))
    (by
      intro σ hσ u hu t ht
      refine mul_le_mul (abs_pmon_le hP1 (hPt t ht) hσ.le) ?_ (by positivity) (by positivity)
      have hℓ : ∀ j, Real.exp (Real.log (N j)) = (((N j : ℚ)) : ℝ) := fun j => by
        rw [Real.exp_log (by exact_mod_cast hN j), Rat.cast_natCast]
      have := prod_pow_eq_exp hℓ t (2 * u + 1)
      simp only [Rat.cast_natCast] at this
      rw [this]
      refine Real.exp_le_exp.2 (mul_le_mul ?_ (hℓL t ht) (hℓ0 t) (by positivity))
      have : (u : ℝ) + 1 ≤ S := by exact_mod_cast hu
      push_cast
      linarith)
    hcount
  have hc₀ : ∀ t, |(c₀ t : ℝ)| ≤ C := fun t => by
    refine le_trans (hc₀C t) ?_
    rw [Nat.cast_prod]
    exact hC
  -- iterate
  refine false_of_iterate A (α := fun j => (N j : ℚ)) (fun j => by exact_mod_cast hN j) hK hI hKI
    hS ?_ hc₀ hc₀s ht₀ hc₀V
  intro i hi' c hc hcs hcV
  have hKm : K₀ - (i + 1) * m + m ≤ K₀ - i * m := by
    have : (i + 1) * m ≤ K₀ := le_trans (Nat.mul_le_mul_right _ hi') hKI.le
    rw [add_mul, one_mul] at this ⊢
    omega
  exact stage_of_bounds v hN (halve_iter_le T₀ i) hc hP1 hPt (by linarith) hΘ hℓL hL0 hδ0 hδt
    hKm (Nat.sub_le _ _) hm hR hW1 hi hii hcV

end Multi
