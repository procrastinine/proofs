module

public import Kpz.Profile.WaveSquareMultiplierKernel

/-!
# Commutators with the positive Fourier projection

For a scalar multiplier the kernel of its commutator with the sign
operator is a divided difference. Commuting with the shift reduces
this to a computation with the single transition from mode −1 to 0.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {K₀ : Op Space} (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))

include hk

lemma sign_self : star K₀ = K₀ := by
  apply ext_matrix
  intro i j
  rw [star_eq_adjoint,adjoint_inner_right,hk,hk]
  split_ifs <;>
    simp only [inner_neg_left,inner_neg_right,orthonormal_iff_ite.mp basis.orthonormal] <;>
    rw [ite_eq_right (by omega),neg_zero]

lemma sign_left (i : ℤ) (v : Space) :
    ⟪basis i,K₀ v⟫_ℂ = if 0 ≤ i then ⟪basis i,v⟫_ℂ else -⟪basis i,v⟫_ℂ := by
  rw [← adjoint_inner_left,← star_eq_adjoint,sign_self hk,hk]
  split <;> simp

namespace Symbol

open Kernels

lemma commutator (f : Symbol) (c : Kernels)
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) = 2 * mode 1 y * (f y - f x)) :
    bracket K₀ (multiplier f) = operator c := by
  apply rigidity c shift
  · have he : multiplier f * multiplier (fourier 1) = multiplier (fourier 1) * multiplier f := by
      rw [← map_mul,← map_mul,mul_comm]
    have hswap : bracket (bracket K₀ (multiplier f)) (multiplier (fourier 1)) =
        bracket (bracket K₀ (multiplier (fourier 1))) (multiplier f) := by
      simp only [bracket,sub_mul,mul_sub,mul_assoc,he,← mul_assoc (multiplier f) (multiplier _)]
      noncomm_ring
    have h₀ : operator initial = bracket K₀ (multiplier (fourier 1)) := op_initial shift hk
    rw [hswap,← h₀]
    simp only [bracket,← operator_input,← operator_output,← map_sub]
    congr 1
    ext ⟨x,y⟩
    simp only [input,output,initial,ContinuousMap.sub_apply,ContinuousMap.coe_mk]
    change 2 * mode 1 y * f y - f x * (2 * mode 1 y) =
        c (x,y) * mode 1 y - mode 1 x * c (x,y)
    linear_combination -hc x y
  intro i j hi hj
  rw [bracket,_root_.sub_apply,inner_sub_right,mul_apply_eq_comp,mul_apply_eq_comp,
    sign_left hk,ite_eq_left hi,hk,ite_eq_left hj,sub_self]

end Symbol

end Kpz.Profile.UniformColour.Certificate.Square.Circle
