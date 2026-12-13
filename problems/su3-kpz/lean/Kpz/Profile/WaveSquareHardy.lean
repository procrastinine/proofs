module

public import Kpz.Profile.WaveSquareFourierMoment
public import Kpz.Profile.WaveSquareLoopSymbol

/-!
# The projection onto nonnegative Fourier modes

The inside and outside conditions for a matrix multiplier can be checked
entry by entry. They mean respectively that it preserves the range and
the kernel of this projection.
-/

@[expose] public section

noncomputable section

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.Operator InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy Symbol

def hardy (K₀ : Op Space) := (2:ℂ)⁻¹ • (K₀ + 1)

lemma reflect_hardy (K₀ : Op Space) : reflect (hardy K₀) = K₀ := by
  rw [reflect,hardy,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),add_sub_cancel_right]

variable {K₀ : Op Space} (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))

include hk

lemma hardy_mode (j : ℤ) : hardy K₀ (basis j) = if 0 ≤ j then basis j else 0 := by
  rw [hardy,smul_apply,add_apply,one_apply_eq_self,hk]
  split
  · rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  simp

lemma hardy_square : hardy K₀ * hardy K₀ = hardy K₀ := by
  apply ext_basis
  intro j
  rw [mul_apply_eq_comp,hardy_mode hk]
  split <;> simp_all only [hardy_mode hk,ite_true,map_zero]

lemma hardy_left (i : ℤ) (v : Space) :
    ⟪basis i,hardy K₀ v⟫_ℂ = if 0 ≤ i then ⟪basis i,v⟫_ℂ else 0 := by
  rw [hardy,smul_apply,add_apply,one_apply_eq_self,inner_smul_right,inner_add_right,sign_left hk]
  split <;> ring

variable {f : Symbol} {g : ℂ → ℂ}

lemma inside_multiplier (h : Differentiable ℂ g) (he : ∀ x, f x = g (mode 1 x)) :
    Inside (hardy K₀) (multiplier f) := by
  apply ext_matrix
  intro i j
  simp only [mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self,zero_apply,inner_sub_right,
    hardy_left hk,hardy_mode hk]
  split_ifs <;> simp only [sub_zero,sub_self,map_zero,inner_zero_right]
  rw [multiplier_entry]
  simp_rw [he]
  exact vanishing_mode h (by omega)

lemma outside_multiplier (h : Differentiable ℂ g) (he : ∀ x, f x = g ((mode 1 x)⁻¹)) :
    Outside (hardy K₀) (multiplier f) := by
  apply ext_matrix
  intro i j
  simp only [mul_apply_eq_comp,_root_.sub_apply,one_apply_eq_self,zero_apply,hardy_left hk,hardy_mode hk]
  split_ifs <;> simp only [sub_zero,sub_self,map_zero,inner_zero_right]
  rw [multiplier_entry]
  simp_rw [he]
  exact vanishing_inv h (by omega)

variable {n : ℕ} {F : Symbol.Table n}

lemma inside_matrix (h : ∀ i j, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    ∀ x, F i j x = g (mode 1 x)) :
    Inside (block n (hardy K₀)) (applyMatrix F) := by
  unfold Inside
  rw [← map_one (block n : Op Space →+* _),← map_sub]
  ext i j : 1
  rw [block_right,block_left,applyMatrix_apply,Matrix.zero_apply]
  obtain ⟨g,hg,he⟩ := h i j
  exact inside_multiplier hk hg he

lemma outside_matrix (h : ∀ i j, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    ∀ x, F i j x = g ((mode 1 x)⁻¹)) :
    Outside (block n (hardy K₀)) (applyMatrix F) := by
  unfold Outside
  rw [← map_one (block n : Op Space →+* _),← map_sub]
  ext i j : 1
  rw [block_right,block_left,applyMatrix_apply,Matrix.zero_apply]
  obtain ⟨g,hg,he⟩ := h i j
  exact outside_multiplier hk hg he

end Kpz.Profile.UniformColour.Certificate.Square.Circle

