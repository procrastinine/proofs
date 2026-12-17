import Kpz.ThermalVertex.Uniform

/-!
# Spin loss for a Yangian gate

Commuting an auxiliary charge through a vertex costs an inverse
power of the rapidity. Its square controls the loss in transmission
after division by the charge variance, uniformly in the auxiliary
dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

theorem spin_bound (v : Fin N → ℝ) (hA : ∀ b, ‖A.T b‖ ≤ t) :
    ‖A.act v‖ ≤ (∑ b, ‖(v b:ℂ)‖) * t := by
  rw [Rep.act,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hA b) (norm_nonneg _)

theorem spin_variance [Nonempty α] (hv : v ≠ 0) (hA : ∀ b, ‖A.T b‖ ≤ t) :
    A.cT ≤ t^2 := by
  obtain ⟨b,_⟩ := Function.ne_iff.mp hv
  have h := (norm_trace _).trans ((norm_mul_le (A.T b) (A.T b)).trans
    (mul_self_le_mul_self (norm_nonneg _) (hA b)))
  rw [A.trace_orth,ite_eq_left rfl,Complex.norm_real,Real.norm_eq_abs,← sq] at h
  exact (le_abs_self _).trans h

theorem length_pos (hv : v ≠ 0) : 0 < ∑ b, v b ^ 2 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨b,mem_univ b,sq_pos_of_ne_zero hb⟩

variable [NeZero d] [Nonempty α]

theorem vertex_cost (h : GateAt A V u R.R) (hu : u ≠ 0) (v : Fin N → ℝ)
    (ht : 0 ≤ t) (hA : ∀ b, ‖A.T b‖ ≤ t) :
    vertexCost R (A.act v) ≤ direction V v * t / |u| := by
  rw [vertexCost,← ad_apply,antisymm,norm_neg,act_aux,map_sum,direction,mul_assoc,
    Finset.sum_mul,Finset.sum_div]
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [map_smul,norm_smul,left_gate h,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (derivative_bound h hu ht hA a) (norm_nonneg _)

theorem vertex_loss (h : GateAt A V u R.R) (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : 0 ≤ t) (hA : ∀ b, ‖A.T b‖ ≤ t)
    (hc : 0 < c) (hl : c*t^2 ≤ A.cT) (hB : 1 ≤ B)
    (hb : (direction V v)^2 / (2*c*(∑ b, v b ^ 2)) ≤ B) :
    u^2 * vertexCost R (A.act v)^2 ≤ 2 * SpinInput.variance A v * B := by
  have hh := (le_div_iff₀ (abs_pos.mpr hu)).mp (vertex_cost h hu v ht hA)
  have hv' := length_pos hv
  calc
    _ = (vertexCost R (A.act v)*|u|)^2 := by rw [mul_pow,sq_abs,mul_comm]
    _ ≤ (direction V v*t)^2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hh 2
    _ = (direction V v)^2 * t^2 := mul_pow _ _ _
    _ ≤ B * (2*c*(∑ b, v b ^ 2)) * t^2 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hb) (sq_nonneg _)
    _ = 2 * (c*t^2 * ∑ b, v b ^ 2) * B := by ring
    _ ≤ _ := by unfold SpinInput.variance; gcongr

end Kpz.ThermalVertex
