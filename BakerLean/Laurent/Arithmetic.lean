/-
Released under Apache 2.0 license.
-/
import BakerLean.Laurent.Liouville
import BakerLean.Laurent.Minor

/-!
# Arithmetic lower bound for Laurent's interpolation determinant

LMN 1995 Lemme 6 (trivial-combinatorics version): a nonzero `KL × KL` minor `Δ` of
`laurentMatrix` over a number field `𝕂` of degree `D` satisfies
`1 ≤ w₀(Δ)^{m₀} · Hz^{D - m₀} · H(α₁)^{(L-1) ∑ r_j} · H(α₂)^{(L-1) ∑ s_j}`,
where `Hz = ∏_{(k,ℓ)} √(∑_j binom(r_j b₂ + s_j b₁, k)²)`.
-/

open NumberField Height

namespace Laurent

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

theorem one_le_laurent_minor {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂)
    (f : Fin K × Fin L → Fin R × Fin S)
    (hΔ : ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0) (w₀ : InfinitePlace 𝕂) :
    1 ≤ w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (∑ j, (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val : ℝ) ^ 2)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) *
        mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val)) := by
  have := one_le_det_liouville ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f)
    (fun i j ↦ (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val : ℤ)) α₁ α₂
    (fun i j ↦ i.2.val * (f j).1.val) (fun i j ↦ i.2.val * (f j).2.val)
    (fun j ↦ (L - 1) * (f j).1.val) (fun j ↦ (L - 1) * (f j).2.val)
    (fun i j ↦ by
      simp only [Matrix.submatrix_apply, id, laurentMatrix, mul_pow, ← pow_mul]
      push_cast; ring_nf)
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt))
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt)) hΔ w₀
  simpa using this

end Laurent
