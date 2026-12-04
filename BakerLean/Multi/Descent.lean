/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Kummer
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi

/-!
# The Kummer descent step (`p = 2`)

Setting: exponent vectors `t ∈ ℕ^n` in a box `∏_j [0, T_j)`, integer coefficients `c_t`, a linear
map `t ↦ p_t = A t ∈ ℤ^d`, positive rationals `α_j`. For `σ ∈ ℕ^d` and a natural number `s` put

* `Gint σ s = ∑_t c_t p_t^σ ∏_j α_j^{t_j s}` (a rational number), and
* `Ghalf σ s = ∑_t c_t p_t^σ ∏_j √α_j^{t_j s}` (the same at the half point `s/2`).

`Van K S` says `Gint σ s = 0` for `|σ| < K` and the odd `s = 1, 3, …, 2S-1`; `HVan K S` is the
same for `Ghalf`.

`Multi.descent`: if no nonempty product of the `α_j` is a square in `ℚ`, `HVan K S` for `c` gives
`Van K S` for a chunk `c'_{t'} = c_{t₀ + 2t'}` (`t₀ ∈ {0,1}^n`) in the box `⌈T/2⌉`, with a prescribed
nonzero coefficient. Proof: split `∏_j √α_j^{t_j s}` by the parity of `t` and use the linear
independence of the `√α_J` (`Multi.sum_sqrtProd_eq_zero`), then substitute `Y ↦ (Y - p_{t₀})/2` in
polynomials of degree `< K` (since `p_{t₀+2t'} = p_{t₀} + 2 p_{t'}`).

`Multi.false_of_van_box_one`: `Van` with `K, S ≥ 1` is impossible in the box `{0}` for `c ≠ 0`.
-/

open Finset

namespace Multi

variable {n d : ℕ}

/-- The box `∏_j [0, T_j)`. -/
def box (T : Fin n → ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun j => range (T j)

lemma mem_box {T t : Fin n → ℕ} : t ∈ box T ↔ ∀ j, t j < T j := by
  simp [box, Fintype.mem_piFinset]

/-- `p_t = A t`. -/
def pvec (A : Matrix (Fin d) (Fin n) ℤ) (t : Fin n → ℕ) (k : Fin d) : ℤ := ∑ j, A k j * t j

/-- `p_t^σ = ∏_k p_{t,k}^{σ_k}`. -/
def pmon (A : Matrix (Fin d) (Fin n) ℤ) (t : Fin n → ℕ) (σ : Fin d → ℕ) : ℤ :=
  ∏ k, pvec A t k ^ σ k

lemma pvec_add_two_mul (A : Matrix (Fin d) (Fin n) ℤ) (t₀ t' : Fin n → ℕ) (k : Fin d) :
    pvec A (fun j => t₀ j + 2 * t' j) k = pvec A t₀ k + 2 * pvec A t' k := by
  simp only [pvec, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

variable (A : Matrix (Fin d) (Fin n) ℤ) (α : Fin n → ℚ) (T : Fin n → ℕ) (c : (Fin n → ℕ) → ℤ)

/-- `∑_t c_t p_t^σ ∏_j α_j^{t_j s}`. -/
def Gint (σ : Fin d → ℕ) (s : ℕ) : ℚ :=
  ∑ t ∈ box T, (c t : ℚ) * (pmon A t σ : ℚ) * ∏ j, α j ^ (t j * s)

/-- `∑_t c_t p_t^σ ∏_j √α_j^{t_j s}`. -/
noncomputable def Ghalf (σ : Fin d → ℕ) (s : ℕ) : ℝ :=
  ∑ t ∈ box T, (c t : ℝ) * (pmon A t σ : ℝ) * ∏ j, Real.sqrt (α j) ^ (t j * s)

/-- Vanishing at the odd integers `s < 2S` for all `|σ| < K`. -/
def Van (K S : ℕ) : Prop :=
  ∀ σ : Fin d → ℕ, ∑ k, σ k < K → ∀ u < S, Gint A α T c σ (2 * u + 1) = 0

/-- Vanishing at the half points `s/2`, `s < 2S` odd, for all `|σ| < K`. -/
def HVan (K S : ℕ) : Prop :=
  ∀ σ : Fin d → ℕ, ∑ k, σ k < K → ∀ u < S, Ghalf A α T c σ (2 * u + 1) = 0

/-! ### Splitting by parity -/

/-- The set of odd coordinates of `t`. -/
def oddSet (t : Fin n → ℕ) : Finset (Fin n) := univ.filter fun j => t j % 2 = 1

lemma oddSet_eq_iff {t t' : Fin n → ℕ} : oddSet t = oddSet t' ↔ ∀ j, t j % 2 = t' j % 2 := by
  constructor
  · intro h j
    have := congrArg (j ∈ ·) h
    simp only [oddSet, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    omega
  · intro h
    ext j
    simp only [oddSet, mem_filter, mem_univ, true_and]
    rw [h j]

variable {α}

lemma sqrt_pow_split (hpos : ∀ j, 0 ≤ α j) (t : Fin n → ℕ) (u : ℕ) (j : Fin n) :
    Real.sqrt (α j) ^ (t j * (2 * u + 1)) =
      (if t j % 2 = 1 then Real.sqrt (α j) * (α j : ℝ) ^ u else 1) *
        (α j : ℝ) ^ (t j / 2 * (2 * u + 1)) := by
  have hsq : Real.sqrt (α j) ^ 2 = (α j : ℝ) := Real.sq_sqrt (by exact_mod_cast hpos j)
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' (t j)
  · have h1 : t j / 2 = a := by omega
    rw [if_neg (by omega), one_mul, h1, ha, mul_assoc, pow_mul, hsq]
  · have h1 : t j / 2 = a := by omega
    have h2 : t j * (2 * u + 1) = 2 * (a * (2 * u + 1) + u) + 1 := by rw [ha]; ring
    rw [if_pos (by omega), h1, h2, pow_succ, pow_mul, hsq, pow_add]
    ring

lemma prod_sqrt_pow (hpos : ∀ j, 0 ≤ α j) (t : Fin n → ℕ) (u : ℕ) :
    ∏ j, Real.sqrt (α j) ^ (t j * (2 * u + 1)) =
      sqrtProd α (oddSet t) *
        (((∏ j ∈ oddSet t, α j ^ u) * ∏ j, α j ^ (t j / 2 * (2 * u + 1)) : ℚ) : ℝ) := by
  rw [prod_congr rfl fun j _ => sqrt_pow_split hpos t u j, prod_mul_distrib]
  push_cast
  rw [← mul_assoc]
  congr 1
  rw [sqrtProd, ← prod_mul_distrib, oddSet, prod_filter]

/-- **Kummer splitting**: vanishing at a half point forces every parity class to vanish. -/
theorem fiber_sum_eq_zero (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j)) {σ : Fin d → ℕ} {u : ℕ}
    (h : Ghalf A α T c σ (2 * u + 1) = 0) (J : Finset (Fin n)) :
    ∑ t ∈ box T with oddSet t = J,
      (c t : ℚ) * (pmon A t σ : ℚ) * ∏ j, α j ^ (t j / 2 * (2 * u + 1)) = 0 := by
  set R : Finset (Fin n) → ℚ := fun J => ∑ t ∈ box T with oddSet t = J,
      (c t : ℚ) * (pmon A t σ : ℚ) * ∏ j, α j ^ (t j / 2 * (2 * u + 1)) with hR
  set g : Finset (Fin n) → ℚ := fun J => (∏ j ∈ J, α j ^ u) * R J with hg
  have hsum : ∑ J ∈ (univ : Finset (Fin n)).powerset, (g J : ℝ) * sqrtProd α J = 0 := by
    rw [← h, Ghalf, powerset_univ,
      ← sum_fiberwise_of_maps_to (g := oddSet) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun J _ => ?_
    rw [hg, hR]
    push_cast
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_sqrt_pow (fun j => (hpos j).le) t u, (mem_filter.1 ht).2]
    push_cast
    ring
  have hgJ := sum_sqrtProd_eq_zero hpos hK univ g hsum J (mem_powerset.2 (subset_univ J))
  exact (mul_eq_zero.1 hgJ).resolve_left
    (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hpos j).ne')

/-! ### From monomials to polynomials -/

/-- If `∑_t c_t p_t^σ w_t = 0` for all `|σ| < K`, the same holds with `p_t^σ` replaced by `Φ(p_t)`
for any polynomial `Φ` of total degree `< K`. -/
lemma sum_eval_eq_zero {F : Finset (Fin n → ℕ)} {w : (Fin n → ℕ) → ℚ} {K : ℕ}
    (h : ∀ σ : Fin d → ℕ, ∑ k, σ k < K → ∑ t ∈ F, (c t : ℚ) * (pmon A t σ : ℚ) * w t = 0)
    (Φ : MvPolynomial (Fin d) ℚ) (hΦ : Φ.totalDegree < K) :
    ∑ t ∈ F, (c t : ℚ) * MvPolynomial.eval (fun k => (pvec A t k : ℚ)) Φ * w t = 0 := by
  simp_rw [MvPolynomial.eval_eq', mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun e he => ?_
  have hdeg : ∑ k, e k < K := by
    have := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    omega
  have := h e hdeg
  calc ∑ t ∈ F, (c t : ℚ) * (Φ.coeff e * ∏ k, (pvec A t k : ℚ) ^ e k) * w t
      = Φ.coeff e * ∑ t ∈ F, (c t : ℚ) * (pmon A t e : ℚ) * w t := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        simp only [pmon]
        push_cast
        ring
    _ = 0 := by rw [this, mul_zero]

/-- `Φ_τ(Y) = ∏_k ((Y_k - a_k)/2)^{τ_k}`. -/
noncomputable def shiftPoly (a : Fin d → ℚ) (τ : Fin d → ℕ) : MvPolynomial (Fin d) ℚ :=
  ∏ k, (MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X k - MvPolynomial.C (a k))) ^ τ k

lemma totalDegree_shiftPoly (a : Fin d → ℚ) (τ : Fin d → ℕ) :
    (shiftPoly a τ).totalDegree ≤ ∑ k, τ k := by
  unfold shiftPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun k _ => ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 : (MvPolynomial.C (1 / 2 : ℚ) *
      (MvPolynomial.X k - MvPolynomial.C (a k))).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
  calc τ k * _ ≤ τ k * 1 := Nat.mul_le_mul_left _ h1
    _ = τ k := mul_one _

lemma eval_shiftPoly (a : Fin d → ℚ) (τ : Fin d → ℕ) (y : Fin d → ℚ) :
    MvPolynomial.eval y (shiftPoly a τ) = ∏ k, ((y k - a k) / 2) ^ τ k := by
  simp only [shiftPoly, map_prod, map_pow, map_mul, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine prod_congr rfl fun k _ => ?_
  ring

/-! ### The descent step -/

/-- **Kummer descent**: half-point vanishing gives vanishing for the chunk `c_{t₀ + 2t'}`,
`t₀ = t₁ mod 2`, in the box `⌈T/2⌉` (its coefficient at `t₁ / 2` is `c_{t₁}`). -/
theorem descent (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j))
    (hsupp : ∀ t, c t ≠ 0 → t ∈ box T) {K S : ℕ} (hH : HVan A α T c K S) (t₁ : Fin n → ℕ) :
    Van A α (fun j => (T j + 1) / 2) (fun t' => c fun j => t₁ j % 2 + 2 * t' j) K S := by
  intro τ hτ u hu
  have hfib : ∀ σ : Fin d → ℕ, ∑ k, σ k < K → ∑ t ∈ box T with oddSet t = oddSet t₁,
      (c t : ℚ) * (pmon A t σ : ℚ) * ∏ j, α j ^ (t j / 2 * (2 * u + 1)) = 0 :=
    fun σ hσ => fiber_sum_eq_zero A T c hpos hK (hH σ hσ u hu) (oddSet t₁)
  have hsub := sum_eval_eq_zero A c hfib
    (shiftPoly (fun k => (pvec A (fun j => t₁ j % 2) k : ℚ)) τ)
    ((totalDegree_shiftPoly _ τ).trans_lt hτ)
  have hdecomp : ∀ t, oddSet t = oddSet t₁ → t = fun j => t₁ j % 2 + 2 * (t j / 2) := by
    intro t ht
    funext j
    have := (oddSet_eq_iff.1 ht) j
    omega
  have hval : ∀ t, oddSet t = oddSet t₁ →
      (c t : ℚ) * MvPolynomial.eval (fun k => (pvec A t k : ℚ))
          (shiftPoly (fun k => (pvec A (fun j => t₁ j % 2) k : ℚ)) τ) *
          ∏ j, α j ^ (t j / 2 * (2 * u + 1)) =
        (c (fun j => t₁ j % 2 + 2 * (t j / 2)) : ℚ) * (pmon A (fun j => t j / 2) τ : ℚ) *
          ∏ j, α j ^ (t j / 2 * (2 * u + 1)) := by
    intro t ht
    have h1 := hdecomp t ht
    rw [eval_shiftPoly, ← h1]
    congr 2
    simp only [pmon]
    push_cast
    refine prod_congr rfl fun k _ => ?_
    have h2 := pvec_add_two_mul A (fun j => t₁ j % 2) (fun j => t j / 2) k
    rw [← h1] at h2
    rw [h2]
    push_cast
    ring
  unfold Gint
  rw [← hsub]
  symm
  refine sum_bij_ne_zero (fun t _ _ => fun j => t j / 2) ?_ ?_ ?_ ?_
  · intro t ht _
    refine mem_box.2 fun j => ?_
    have := mem_box.1 (mem_filter.1 ht).1 j
    show t j / 2 < (T j + 1) / 2
    omega
  · intro t ht _ t' ht' _ h
    rw [hdecomp t (mem_filter.1 ht).2, hdecomp t' (mem_filter.1 ht').2]
    funext j
    have : t j / 2 = t' j / 2 := congrFun h j
    show t₁ j % 2 + 2 * (t j / 2) = t₁ j % 2 + 2 * (t' j / 2)
    rw [this]
  · intro t' _ ht'
    have hc : c (fun j => t₁ j % 2 + 2 * t' j) ≠ 0 := by
      intro h0
      apply ht'
      simp [h0]
    have hdivj : ∀ j, (t₁ j % 2 + 2 * t' j) / 2 = t' j := fun j => by omega
    have hdiv : (fun j => (t₁ j % 2 + 2 * t' j) / 2) = t' := funext hdivj
    have hodd : oddSet (fun j => t₁ j % 2 + 2 * t' j) = oddSet t₁ :=
      oddSet_eq_iff.2 fun j => by show (t₁ j % 2 + 2 * t' j) % 2 = t₁ j % 2; omega
    refine ⟨fun j => t₁ j % 2 + 2 * t' j, mem_filter.2 ⟨hsupp _ hc, hodd⟩, ?_, hdiv⟩
    rw [hval _ hodd]
    simp only [hdivj]
    exact ht'
  · intro t ht _
    exact hval t (mem_filter.1 ht).2

/-- At the end of the descent the box is `{0}`, and `Van` with `K, S ≥ 1` kills `c_0`. -/
theorem false_of_van_box_one {c : (Fin n → ℕ) → ℤ} (hsupp : ∀ t, c t ≠ 0 → t ∈ box fun _ => 1)
    {t₁ : Fin n → ℕ} (ht₁ : c t₁ ≠ 0) {K S : ℕ} (hK : 0 < K) (hS : 0 < S)
    (hV : Van A α (fun _ => 1) c K S) : False := by
  have h0 := hV 0 (by simpa using hK) 0 hS
  have hbox : box (fun _ : Fin n => 1) = {0} := by
    ext t
    simp only [mem_box, mem_singleton]
    constructor
    · intro h
      funext j
      have := h j
      simp only [Pi.zero_apply]
      omega
    · rintro rfl j
      simp
  have ht₁0 : t₁ = 0 := by
    have := hsupp t₁ ht₁
    rw [hbox, mem_singleton] at this
    exact this
  rw [Gint, hbox, sum_singleton] at h0
  simp [pmon] at h0
  exact ht₁ (ht₁0 ▸ h0)

end Multi
