module

public import Squeezing.GraphEnergyClippedPath

@[expose] public section

/-!
# A vector-valued Bessel inequality

Orthogonal real rows need not have unit norm. The same estimate will
be used for scalar prefix sums and vectors obtained by applying a
spin at a single site.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable {ι κ H : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : ι → κ → ℝ} {d : ι → ℝ}

def project (a : ι → κ → ℝ) (w : κ → H) (k : ι) := ∑ i, a k i • w i

omit [Fintype ι] [DecidableEq ι] in
theorem project_inner (a : ι → κ → ℝ) (w : κ → H) (k : ι) (x : H) :
    ⟪project a w k,x⟫_ℝ = ∑ i, a k i * ⟪w i,x⟫_ℝ := by
  simp only [project,sum_inner,real_inner_smul_left]

theorem synthesis
    (h : ∀ k l, ∑ i, a k i*a l i = if k = l then d k else 0)
    (w : ι → H) :
    ∑ i, ‖∑ k, a k i • w k‖^2 = ∑ k, d k * ‖w k‖^2 := by
  simp only [←real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  simp only [← sum_mul,h,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem bessel
    (h : ∀ k l, ∑ i, a k i*a l i = if k = l then d k else 0)
    (hd : ∀ k, 0 < d k) (w : κ → H) :
    ∑ k, ‖project a w k‖^2 / d k ≤ ∑ i, ‖w i‖^2 := by
  let b := fun k => (d k)⁻¹ • project a w k
  have h₁ : (∑ i, ‖∑ k, a k i • b k‖^2) = ∑ k, ‖project a w k‖^2/d k := by
    rw [synthesis h]
    apply sum_congr rfl
    intro k _
    rw [show b k = _ from rfl,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp [(hd k).ne']
  have h₂ : (∑ i, ⟪w i,∑ k, a k i • b k⟫_ℝ) = ∑ k, ‖project a w k‖^2/d k := by
    simp only [inner_sum,real_inner_smul_right]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [←project_inner]
    simp only [b,real_inner_smul_right,real_inner_self_eq_norm_sq,div_eq_mul_inv]
    ring
  have hc := sum_nonneg (s := (univ : Finset κ)) fun i _ =>
    sq_nonneg ‖w i - ∑ k, a k i • b k‖
  simp only [norm_sub_sq (𝕜:=ℝ) ,
    RCLike.re_to_real, sum_sub_distrib,sum_add_distrib,←mul_sum,h₁,h₂] at hc
  linarith

end Path

end Squeezing.GraphEnergy.Clipped
