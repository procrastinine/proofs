module

public import Squeezing.MixedGaussian
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Partial trace over a field Hilbert space

A spin-field vector is a finite array of field vectors indexed by
spin configurations. Its reduced density matrix is their Gram matrix,
so applying a common field isometry does not change the answer. We
compare it directly with the projected Gaussian integral when the
field has an $L^2$ realization.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory
open scoped InnerProductSpace

variable {r N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def partialTrace (ψ : Config N → E) : Op N :=
  ∑ i, ∑ j, ⟪ψ j,ψ i⟫_ℂ •
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single j (1:ℂ))

theorem partial_element (ψ : Config N → E) (x y : Config N) :
    element (partialTrace ψ) x y = ⟪ψ y,ψ x⟫_ℂ := by
  simp only [partialTrace,element,sum_apply,smul_apply,inner_sum,inner_smul_right,
    InnerProductSpace.rankOne_apply]
  simp [EuclideanSpace.inner_single_left]

theorem field_isometry (S : E →ₗᵢ[ℂ] F) (ψ : Config N → E) :
    partialTrace (fun x => S (ψ x)) = partialTrace ψ := by
  apply element_ext
  intro x y
  rw [partial_element,partial_element,S.inner_map_map]

abbrev FieldL2 (r N : ℕ) := Lp ℂ 2 (projected r N vacuum)

theorem partial_wave (S : E →ₗᵢ[ℂ] FieldL2 r N) (ψ : Config N → E)
    (i d : Fin r) (g : ℝ) (V : Op N)
    (h : ∀ x, ∀ᵐ u ∂projected r N vacuum, S (ψ x) u = wave i d g V u x) :
    partialTrace ψ = reduction vacuum (wave i d g V) := by
  apply element_ext
  intro x y
  rw [partial_element,←S.inner_map_map,L2.inner_def,wave_element]
  apply integral_congr_ae
  filter_upwards [h x,h y] with u hu hv
  rw [hu,hv,RCLike.inner_apply]
  rfl

theorem linear_combination_L2 {ι : Type*} [Fintype ι] (S : E →ₗᵢ[ℂ] FieldL2 r N)
    (c : ι → ℂ) (ψ : ι → E) :
    ∀ᵐ u ∂projected r N vacuum,
      S (∑ i, c i • ψ i) u = ∑ i, c i * S (ψ i) u := by
  simp only [map_sum,map_smul]
  have he : ∀ᵐ u ∂projected r N vacuum,
      ∀ i, (c i • S (ψ i) : FieldL2 r N) u = c i * S (ψ i) u :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • S (ψ i)),he] with u hu hv
  rw [hu,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hv i

theorem spin_apply (A : Op N) (v : Space N) (x : Config N) :
    A v x = ∑ y,element A x y * v y := by
  have h : ⟪EuclideanSpace.single x 1,A v⟫_ℂ = A v x := by
    simp [EuclideanSpace.inner_single_left]
  rw [←h]
  conv_lhs => rw [orthogonal_expansion v]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,element]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem wave_expansion (i d : Fin r) (g : ℝ) (V : Op N) (u : Field r N) (x : Config N) :
    wave i d g V u x = phase (-g) (u d) x *
      ∑ y, (element V x y * plusX N y) * phase g (u i) y := by
  change phase (-g) (u d) x * V (rotation g (u i) (plusX N)) x = _
  rw [spin_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [rotation,diagonal_apply]
  ring

end Squeezing.Mixed
