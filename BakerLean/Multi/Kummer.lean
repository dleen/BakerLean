/-
Released under Apache 2.0 license.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Linear independence of square roots (the Kummer step with `p = 2`)

Let `α_j` (`j ∈ ι`) be positive rationals such that no product `∏_{j ∈ J} α_j` over a nonempty
finite `J` is a square in `ℚ`. Then the real numbers `√α_J = ∏_{j ∈ J} √α_j` are linearly
independent over `ℚ`.

This is the input from Kummer theory used in the descent step of Baker's method for `n`
logarithms (Waldschmidt, Acta Arith. 37 (1980); Cetraro notes §5.2 g).

The proof is elementary: for `F_s = ℚ(√α_j : j ∈ s)` we show by induction on `s`
* (`SqRat`) an element `x ∈ F_s` with `x² ∈ ℚ` is `q √α_J` for some `J ⊆ s`, `q ∈ ℚ`;
* hence `√α_i ∉ F_s` for `i ∉ s`, so `F_{s ∪ {i}} = F_s + F_s √α_i` with unique coefficients;
* and so the `√α_J`, `J ⊆ s`, are linearly independent.

Main results:
* `Multi.sum_sqrtProd_eq_zero`: `∑_{J ⊆ s} g_J √α_J = 0` forces all `g_J = 0`.
* `Multi.linearIndependent_sqrtProd`: the family `J ↦ √α_J` is linearly independent over `ℚ`.
-/

open Finset

namespace Multi

/-! ### Quadratic extensions inside `ℝ` -/

/-- For an intermediate field `F` of `ℝ / ℚ` and `r ∉ F` with `r² ∈ F`, the set `F + F r` is an
intermediate field. -/
noncomputable def quadExt (F : IntermediateField ℚ ℝ) (r : ℝ) (hr2 : r ^ 2 ∈ F) (hr : r ∉ F) :
    IntermediateField ℚ ℝ where
  carrier := {x | ∃ a ∈ F, ∃ b ∈ F, x = a + b * r}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a * c + b * d * r ^ 2, add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) hr2),
      a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by ring⟩
  algebraMap_mem' q := ⟨algebraMap ℚ ℝ q, F.algebraMap_mem q, 0, zero_mem F, by ring⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hN : a ^ 2 - b ^ 2 * r ^ 2 ∈ F := sub_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) hr2)
    by_cases hN0 : a ^ 2 - b ^ 2 * r ^ 2 = 0
    · by_cases hb0 : b = 0
      · subst hb0
        have ha0 : a = 0 := by simpa using hN0
        subst ha0
        exact ⟨0, zero_mem F, 0, zero_mem F, by simp⟩
      · exfalso
        have hsq : r ^ 2 = (a / b) ^ 2 := by
          field_simp
          linear_combination -hN0
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
        · exact hr (h ▸ div_mem ha hb)
        · exact hr (h ▸ neg_mem (div_mem ha hb))
    · refine ⟨a / (a ^ 2 - b ^ 2 * r ^ 2), div_mem ha hN, -b / (a ^ 2 - b ^ 2 * r ^ 2),
        div_mem (neg_mem hb) hN, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      field_simp
      ring

/-- Uniqueness of the coefficients in `F + F r` when `r ∉ F`. -/
lemma eq_zero_of_add_mul_eq_zero {F : IntermediateField ℚ ℝ} {r : ℝ} (hr : r ∉ F) {a b : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) (h : a + b * r = 0) : a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    exact ⟨by simpa using h, rfl⟩
  · exfalso
    apply hr
    have : r = -a / b := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem ha) hb

/-! ### The fields `ℚ(√α_j : j ∈ s)` -/

variable {ι : Type*} (α : ι → ℚ)

/-- `√α_J = ∏_{j ∈ J} √α_j`. -/
noncomputable def sqrtProd (J : Finset ι) : ℝ := ∏ j ∈ J, Real.sqrt (α j)

/-- The field `ℚ(√α_j : j ∈ s)` inside `ℝ`. -/
noncomputable def sqrtField (s : Finset ι) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun j => Real.sqrt (α j)) '' (s : Set ι))

lemma sqrt_mem_sqrtField {s : Finset ι} {j : ι} (hj : j ∈ s) :
    Real.sqrt (α j) ∈ sqrtField α s :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

lemma sqrtProd_mem_sqrtField {s J : Finset ι} (hJ : J ⊆ s) : sqrtProd α J ∈ sqrtField α s :=
  prod_mem fun _ hj => sqrt_mem_sqrtField α (hJ hj)

lemma sqrtProd_insert [DecidableEq ι] {i : ι} {J : Finset ι} (hi : i ∉ J) :
    sqrtProd α (insert i J) = sqrtProd α J * Real.sqrt (α i) := by
  rw [sqrtProd, prod_insert hi, sqrtProd, mul_comm]

lemma sqrtProd_sq (hpos : ∀ j, 0 ≤ α j) (J : Finset ι) :
    sqrtProd α J ^ 2 = ((∏ j ∈ J, α j : ℚ) : ℝ) := by
  rw [sqrtProd, ← prod_pow, Rat.cast_prod]
  exact prod_congr rfl fun j _ => Real.sq_sqrt (by exact_mod_cast hpos j)

lemma sqrt_sq_mem_sqrtField (hpos : ∀ j, 0 ≤ α j) (s : Finset ι) (i : ι) :
    Real.sqrt (α i) ^ 2 ∈ sqrtField α s := by
  rw [Real.sq_sqrt (by exact_mod_cast hpos i)]
  exact SubfieldClass.ratCast_mem _ _

/-- `ℚ(√α_j : j ∈ s ∪ {i}) ⊆ F + F √α_i` with `F = ℚ(√α_j : j ∈ s)`. -/
lemma sqrtField_insert_le [DecidableEq ι] {s : Finset ι} {i : ι}
    (hr2 : Real.sqrt (α i) ^ 2 ∈ sqrtField α s) (hr : Real.sqrt (α i) ∉ sqrtField α s) :
    sqrtField α (insert i s) ≤ quadExt (sqrtField α s) _ hr2 hr := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  rcases mem_insert.1 (mem_coe.1 hj) with rfl | hj
  · exact ⟨0, zero_mem _, 1, one_mem _, by ring⟩
  · exact ⟨Real.sqrt (α j), sqrt_mem_sqrtField α hj, 0, zero_mem _, by ring⟩

/-- The property `A(s)`: an element of `ℚ(√α_j : j ∈ s)` whose square is rational is a rational
multiple of some `√α_J`, `J ⊆ s`. -/
def SqRat (s : Finset ι) : Prop :=
  ∀ x ∈ sqrtField α s, (∃ q : ℚ, x ^ 2 = q) → ∃ J ⊆ s, ∃ q : ℚ, x = q * sqrtProd α J

variable {α}

/-- From `A(s)`: `√α_i ∉ ℚ(√α_j : j ∈ s)` for `i ∉ s`. -/
lemma sqrt_not_mem_of_sqRat [DecidableEq ι] (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset ι, J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j)) {s : Finset ι}
    (hA : SqRat α s) {i : ι} (hi : i ∉ s) : Real.sqrt (α i) ∉ sqrtField α s := by
  intro hmem
  have hαi : (0 : ℝ) ≤ α i := by exact_mod_cast (hpos i).le
  obtain ⟨J, hJ, q, hq⟩ := hA _ hmem ⟨α i, Real.sq_sqrt hαi⟩
  have hiJ : i ∉ J := fun h => hi (hJ h)
  apply hK (insert i J) (insert_nonempty i J)
  have h1 : ((α i : ℚ) : ℝ) = ((q ^ 2 * ∏ j ∈ J, α j : ℚ) : ℝ) := by
    rw [← Real.sq_sqrt hαi, hq, mul_pow, sqrtProd_sq α (fun j => (hpos j).le)]
    push_cast
    ring
  have h2 : α i = q ^ 2 * ∏ j ∈ J, α j := by exact_mod_cast h1
  refine ⟨q * ∏ j ∈ J, α j, ?_⟩
  rw [prod_insert hiJ, h2]
  ring

/-- `A(s)` holds for every finite `s`. -/
theorem sqRat [DecidableEq ι] (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset ι, J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j)) (s : Finset ι) :
    SqRat α s := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx _
    rw [sqrtField, coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.mem_bot] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨∅, subset_refl _, q, by simp [sqrtProd]⟩
  | insert i s hi IH =>
    intro x hx hxq
    obtain ⟨q, hq⟩ := hxq
    have hαi : (0 : ℝ) < α i := by exact_mod_cast hpos i
    have hr2' : Real.sqrt (α i) ^ 2 = (α i : ℝ) := Real.sq_sqrt hαi.le
    have hr2 := sqrt_sq_mem_sqrtField α (fun j => (hpos j).le) s i
    have hrF := sqrt_not_mem_of_sqRat hpos hK IH hi
    have hx' := sqrtField_insert_le α hr2 hrF hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have key : (a ^ 2 + b ^ 2 * Real.sqrt (α i) ^ 2 - q) + ((a + a) * b) * Real.sqrt (α i) = 0 := by
      rw [← hq]
      ring
    obtain ⟨-, hab⟩ := eq_zero_of_add_mul_eq_zero hrF
      (sub_mem (add_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) hr2))
        (SubfieldClass.ratCast_mem _ q))
      (mul_mem (add_mem ha ha) hb) key
    rcases mul_eq_zero.1 hab with h | hb0
    · have ha0 : a = 0 := by linarith
      subst ha0
      have hbq : b ^ 2 = ((q / α i : ℚ) : ℝ) := by
        rw [Rat.cast_div, eq_div_iff hαi.ne', ← hr2', ← hq]
        ring
      obtain ⟨J, hJ, q', hq'⟩ := IH b hb ⟨q / α i, hbq⟩
      have hiJ : i ∉ J := fun h => hi (hJ h)
      refine ⟨insert i J, insert_subset_insert i hJ, q', ?_⟩
      rw [sqrtProd_insert α hiJ, hq']
      ring
    · subst hb0
      obtain ⟨J, hJ, q', hq'⟩ := IH a ha ⟨q, by rw [← hq]; ring⟩
      exact ⟨J, hJ.trans (subset_insert _ _), q', by rw [hq']; ring⟩

/-- **Linear independence of square roots** (finite form): if `∑_{J ⊆ s} g_J √α_J = 0` with
rational `g_J`, then all `g_J` vanish. -/
theorem sum_sqrtProd_eq_zero [DecidableEq ι] (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset ι, J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j)) (s : Finset ι) :
    ∀ g : Finset ι → ℚ, ∑ J ∈ s.powerset, (g J : ℝ) * sqrtProd α J = 0 →
      ∀ J ∈ s.powerset, g J = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg J hJ
    rw [powerset_empty, sum_singleton, sqrtProd, prod_empty, mul_one] at hg
    rw [mem_powerset, subset_empty] at hJ
    subst hJ
    exact_mod_cast hg
  | insert i s hi IH =>
    intro g hg J hJ
    have hrF := sqrt_not_mem_of_sqRat hpos hK (sqRat hpos hK s) hi
    have hdisj : Disjoint s.powerset (s.powerset.image (insert i)) := by
      rw [disjoint_left]
      intro K hK1 hK2
      obtain ⟨K', -, rfl⟩ := mem_image.1 hK2
      exact hi (mem_powerset.1 hK1 (mem_insert_self i K'))
    have hinj : Set.InjOn (insert i) (s.powerset : Set (Finset ι)) := by
      intro K hK K' hK' h
      have hiK : i ∉ K := fun h' => hi (mem_powerset.1 hK h')
      have hiK' : i ∉ K' := fun h' => hi (mem_powerset.1 hK' h')
      rw [← erase_insert hiK, ← erase_insert hiK']
      exact congrArg (fun L => L.erase i) h
    rw [powerset_insert, sum_union hdisj, sum_image hinj] at hg
    have hsplit : (∑ K ∈ s.powerset, (g K : ℝ) * sqrtProd α K) +
        (∑ K ∈ s.powerset, (g (insert i K) : ℝ) * sqrtProd α K) * Real.sqrt (α i) = 0 := by
      rw [← hg, sum_mul]
      congr 1
      refine sum_congr rfl fun K hK => ?_
      rw [sqrtProd_insert α (fun h' => hi (mem_powerset.1 hK h'))]
      ring
    have hmem : ∀ f : Finset ι → ℚ,
        ∑ K ∈ s.powerset, (f K : ℝ) * sqrtProd α K ∈ sqrtField α s := fun f =>
      sum_mem fun K hK => mul_mem (SubfieldClass.ratCast_mem _ _)
        (sqrtProd_mem_sqrtField α (mem_powerset.1 hK))
    obtain ⟨h1, h2⟩ := eq_zero_of_add_mul_eq_zero hrF (hmem g) (hmem fun K => g (insert i K))
      hsplit
    by_cases hiJ : i ∈ J
    · have hJ' : J.erase i ∈ s.powerset := by
        rw [mem_powerset]
        intro j hj
        have hjJ := mem_of_mem_erase hj
        rcases mem_insert.1 (mem_powerset.1 hJ hjJ) with rfl | h
        · exact absurd hj (notMem_erase _ _)
        · exact h
      have := IH (fun K => g (insert i K)) h2 (J.erase i) hJ'
      simpa [insert_erase hiJ] using this
    · refine IH g h1 J ?_
      rw [mem_powerset] at hJ ⊢
      intro j hj
      rcases mem_insert.1 (hJ hj) with rfl | h
      · exact absurd hj hiJ
      · exact h

/-- **Linear independence of square roots** over `ℚ`: if the `α_j` are positive and no product
over a nonempty `J` is a square, then the `√α_J = ∏_{j ∈ J} √α_j` are linearly independent. -/
theorem linearIndependent_sqrtProd [Fintype ι] [DecidableEq ι] (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset ι, J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j)) :
    LinearIndependent ℚ (sqrtProd α) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg J
  refine sum_sqrtProd_eq_zero hpos hK univ g ?_ J (by simp)
  rw [powerset_univ]
  simpa only [Rat.smul_def] using hg

/-! ### A spanning set, and the degree bound `[ℚ(√α_j : j ∈ s) : ℚ] ≤ 2^|s|` -/

variable (α)

/-- Every element of `ℚ(√α_j : j ∈ s)` is a rational combination of the `√α_J`, `J ⊆ s`
(no Kummer hypothesis needed). -/
theorem mem_span_of_mem_sqrtField [DecidableEq ι] (hpos : ∀ j, 0 ≤ α j) (s : Finset ι) :
    ∀ x ∈ sqrtField α s,
      x ∈ Submodule.span ℚ ((s.powerset.image (sqrtProd α) : Finset ℝ) : Set ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [sqrtField, coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.mem_bot] at hx
    obtain ⟨q, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ q (Submodule.subset_span ?_)
    simp [sqrtProd]
  | insert i s hi IH =>
    intro x hx
    have hsub : ((s.powerset.image (sqrtProd α) : Finset ℝ) : Set ℝ) ⊆
        (((insert i s).powerset.image (sqrtProd α) : Finset ℝ) : Set ℝ) := by
      exact_mod_cast image_subset_image (powerset_mono.2 (subset_insert i s))
    by_cases hr : Real.sqrt (α i) ∈ sqrtField α s
    · have hle : sqrtField α (insert i s) ≤ sqrtField α s := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨j, hj, rfl⟩
        rcases mem_insert.1 (mem_coe.1 hj) with rfl | hj
        · exact hr
        · exact sqrt_mem_sqrtField α hj
      exact Submodule.span_mono hsub (IH x (hle hx))
    · obtain ⟨a, ha, b, hb, rfl⟩ :=
        sqrtField_insert_le α (sqrt_sq_mem_sqrtField α hpos s i) hr hx
      refine add_mem (Submodule.span_mono hsub (IH a ha)) ?_
      have hbS := IH b hb
      clear hx hb
      induction hbS using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨J, hJ, rfl⟩ := mem_image.1 (mem_coe.1 hy)
        have hJs := mem_powerset.1 hJ
        have hiJ : i ∉ J := fun h => hi (hJs h)
        rw [← sqrtProd_insert α hiJ]
        exact Submodule.subset_span
          (mem_coe.2 (mem_image_of_mem _ (mem_powerset.2 (insert_subset_insert i hJs))))
      | zero => simp
      | add y z _ _ hy hz =>
        rw [add_mul]
        exact add_mem hy hz
      | smul q y _ hy =>
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ q hy

/-- `[ℚ(√α_j : j ∈ s) : ℚ] ≤ 2^|s|`. -/
theorem finrank_sqrtField_le [DecidableEq ι] (hpos : ∀ j, 0 ≤ α j) (s : Finset ι) :
    Module.finrank ℚ (sqrtField α s) ≤ 2 ^ s.card := by
  rw [← IntermediateField.finrank_eq_finrank_subalgebra, ← Subalgebra.finrank_toSubmodule]
  calc Module.finrank ℚ (Subalgebra.toSubmodule (sqrtField α s).toSubalgebra)
      ≤ Module.finrank ℚ
          (Submodule.span ℚ ((s.powerset.image (sqrtProd α) : Finset ℝ) : Set ℝ)) :=
        Submodule.finrank_mono fun x hx => mem_span_of_mem_sqrtField α hpos s x hx
    _ ≤ (s.powerset.image (sqrtProd α)).card := finrank_span_finset_le_card _
    _ ≤ s.powerset.card := card_image_le
    _ = 2 ^ s.card := card_powerset s

end Multi
