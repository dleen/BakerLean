/-
Released under Apache 2.0 license.
-/
import BakerLean.Multi.Descent
import Mathlib.Logic.Function.Iterate

/-!
# Iterating stage and descent

`Multi.false_of_iterate`: start from `c₀ ≠ 0` (bounded by `C`, supported in the box `T₀`) with
`Van K₀ S`. Suppose that at every stage `i < I` (box `T^{(i)} = ⌈T₀ / 2^i⌉`, order
`K₀ - i m`) *every* coefficient family bounded by `C` and supported in the box satisfies the stage
implication `Van (K₀ - i m) ⇒ HVan (K₀ - (i+1) m)`. Then descent (`Multi.descent`) produces a
nonzero chunk for the next stage, still bounded by `C`. If `T₀ ≤ 2^I` and `I m < K₀` we reach
the box `{0}` with positive order, contradicting `Multi.false_of_van_box_one`.

This file is purely combinatorial: the analysis is in the stage hypothesis.
-/

open Finset

namespace Multi

variable {n d : ℕ}

/-- `⌈T/2⌉`, coordinatewise. -/
def halve (T : Fin n → ℕ) : Fin n → ℕ := fun j => (T j + 1) / 2

lemma halve_iter_le_one {I : ℕ} : ∀ {T : Fin n → ℕ}, (∀ j, T j ≤ 2 ^ I) →
    ∀ j, (halve^[I] T) j ≤ 1 := by
  induction I with
  | zero => intro T h j; simpa using h j
  | succ I ih =>
    intro T h j
    rw [Function.iterate_succ_apply]
    refine ih (fun j => ?_) j
    have := h j
    rw [pow_succ] at this
    simp only [halve]
    omega

variable (A : Matrix (Fin d) (Fin n) ℤ) {α : Fin n → ℚ}

/-- Enlarging the box does not change `Gint` when the coefficients live in the smaller box. -/
lemma van_mono {T T' : Fin n → ℕ} {c : (Fin n → ℕ) → ℤ}
    (hsupp : ∀ t, c t ≠ 0 → t ∈ box T) (hTT' : ∀ j, T j ≤ T' j) {K S : ℕ}
    (h : Van A α T c K S) : Van A α T' c K S := by
  intro σ hσ u hu
  have h1 := h σ hσ u hu
  rw [Gint] at h1 ⊢
  rw [← h1]
  symm
  refine sum_subset (fun t ht => mem_box.2 fun j => lt_of_lt_of_le (mem_box.1 ht j) (hTT' j)) ?_
  intro t _ ht
  have : c t = 0 := by
    by_contra hc
    exact ht (hsupp t hc)
  simp [this]

/-- **The iteration.** -/
theorem false_of_iterate (hpos : ∀ j, 0 < α j)
    (hK : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ j ∈ J, α j))
    {T₀ : Fin n → ℕ} {C : ℝ} {K₀ S m I : ℕ} (hI : ∀ j, T₀ j ≤ 2 ^ I) (hKI : I * m < K₀)
    (hS : 0 < S)
    (hstage : ∀ i < I, ∀ c : (Fin n → ℕ) → ℤ, (∀ t, |(c t : ℝ)| ≤ C) →
      (∀ t, c t ≠ 0 → t ∈ box (halve^[i] T₀)) →
      Van A α (halve^[i] T₀) c (K₀ - i * m) S → HVan A α (halve^[i] T₀) c (K₀ - (i + 1) * m) S)
    {c₀ : (Fin n → ℕ) → ℤ} (hC : ∀ t, |(c₀ t : ℝ)| ≤ C) (hsupp : ∀ t, c₀ t ≠ 0 → t ∈ box T₀)
    {t₀ : Fin n → ℕ} (ht₀ : c₀ t₀ ≠ 0) (hV : Van A α T₀ c₀ K₀ S) : False := by
  have claim : ∀ i ≤ I, ∃ c : (Fin n → ℕ) → ℤ, (∀ t, |(c t : ℝ)| ≤ C) ∧
      (∀ t, c t ≠ 0 → t ∈ box (halve^[i] T₀)) ∧ (∃ t, c t ≠ 0) ∧
      Van A α (halve^[i] T₀) c (K₀ - i * m) S := by
    intro i
    induction i with
    | zero => intro _; exact ⟨c₀, hC, hsupp, ⟨t₀, ht₀⟩, by simpa using hV⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, hcC, hcs, ⟨t₁, ht₁⟩, hcV⟩ := ih (by omega)
      have hH := hstage i (by omega) c hcC hcs hcV
      have hD := descent (A := A) (T := halve^[i] T₀) (c := c) hpos hK hcs hH t₁
      refine ⟨fun t' => c fun j => t₁ j % 2 + 2 * t' j, fun t' => hcC _, ?_, ⟨fun j => t₁ j / 2, ?_⟩,
        ?_⟩
      · intro t' ht'
        have hm := mem_box.1 (hcs _ ht')
        rw [Function.iterate_succ_apply']
        refine mem_box.2 fun j => ?_
        have := hm j
        simp only [halve]
        omega
      · have : (fun j => t₁ j % 2 + 2 * (t₁ j / 2)) = t₁ := funext fun j => by omega
        simpa [this] using ht₁
      · rw [Function.iterate_succ_apply']
        exact hD
  obtain ⟨c, -, hcs, ⟨t₁, ht₁⟩, hcV⟩ := claim I le_rfl
  have hle := halve_iter_le_one hI
  have hs1 : ∀ t, c t ≠ 0 → t ∈ box fun _ => 1 := fun t ht =>
    mem_box.2 fun j => lt_of_lt_of_le (mem_box.1 (hcs t ht) j) (hle j)
  exact false_of_van_box_one A hs1 ht₁ (by omega) hS
    (van_mono A hcs (fun j => hle j) hcV)

end Multi
