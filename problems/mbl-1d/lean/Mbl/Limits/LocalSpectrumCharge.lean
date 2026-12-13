module

public import Mbl.Limits.LocalSpectrumMeasure

/-!
# Removing an exactly conserved observable

Projecting a probe off any conserved direction removes the same weight
from the squared norm of every time average and from the invariant
projection. The weight is precisely the squared overlap divided by
the squared norm of the conserved observable.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

/-- Removing a conserved component changes the whole correlation by
a constant, so all nonzero frequencies are unaffected. -/
theorem remove_correlation (ha : A ∈ D.fixed) (ho : ⟪x-A,A⟫_ℂ = 0) (t : ℝ) :
    ⟪x,D.U t x⟫_ℂ = ⟪x-A,D.U t (x-A)⟫_ℂ + ((‖A‖^2 : ℝ) : ℂ) := by
  have h₁ : ⟪A,D.U t (x-A)⟫_ℂ = 0 := by
    have hh := (D.U t).inner_map_map A (x-A)
    rw [D.mem_fixed.mp ha t] at hh
    exact hh.trans (inner_eq_zero_symm.mp ho)
  have he : x = (x-A) + A := (sub_add_cancel _ _).symm
  calc
    _ = ⟪(x-A)+A,D.U t ((x-A)+A)⟫_ℂ := congrArg (fun y => ⟪y,D.U t y⟫_ℂ) he
    _ = _ := by rw [map_add,D.mem_fixed.mp ha t,inner_add_left,inner_add_right,
      inner_add_right,h₁,ho,zero_add,add_zero,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]

variable [CompleteSpace E]

theorem remove_average (ha : A ∈ D.fixed) (ho : ⟪x-A,A⟫_ℂ = 0) (hT : 0 < T) :
    ‖D.mean 0 T x‖^2 = ‖D.mean 0 T (x-A)‖^2 + ‖A‖^2 := by
  have he (t : ℝ) : ⟪A,D.U t (x-A)⟫_ℂ = 0 := by
    have hh := (D.U t).inner_map_map A (x-A)
    rw [D.mem_fixed.mp ha t] at hh
    exact hh.trans (inner_eq_zero_symm.mp ho)
  have hh : ⟪D.mean 0 T (x-A),A⟫_ℂ = 0 := by
    apply inner_eq_zero_symm.mp
    simp only [D.mean_inner, he, intervalIntegral.integral_zero, smul_zero]
  have hf : D.mean 0 T A = A := by
    simp only [mean,D.mem_fixed.mp ha,intervalIntegral.integral_const,sub_zero,
      inv_smul_smul₀ hT.ne']
  have hm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hh
  simp only [← sq] at hm
  refine Eq.trans ?_ hm
  rw [D.mean_sub, hf, sub_add_cancel]

theorem remove_memory (ha : A ∈ D.fixed) (ho : ⟪x-A,A⟫_ℂ = 0) :
    D.memory x = D.memory (x-A) + ‖A‖^2 := by
  have ht (y : E) : Tendsto (fun T : ℝ => D.mean 0 T y) atTop (𝓝 (D.conserved y)) :=
    D.mean_ergodic (a := fun _ => 0) (b := id) (by simp only [sub_zero]; exact tendsto_id) y
  refine tendsto_nhds_unique (((ht x).norm.pow 2).congr' ?_)
    (((ht (x-A)).norm.pow 2).add_const (‖A‖^2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hp
  exact remove_average ha ho hp

/-- Zero-frequency weight for a probe of arbitrary positive norm. -/
theorem memory_eq_mass (hx : 0 < ‖x‖) {μ : Measure ℝ}
    (hμ : ∀ t, ⟪x,D.U t x⟫_ℂ = charFun μ t) :
    D.memory x = μ.real {0} := by
  obtain ⟨ν,hν,he⟩ := normalize_probe hx hμ
  rw [← he]
  change D.memory x = ‖x‖^2 * atom ν
  rw [← hν.memory_eq_atom]
  unfold memory conserved
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
  field_simp

omit [CompleteSpace E] in
/-- Formula for the correction in the direction of an energy or charge. -/
theorem charge_weight (x H : E) :
    ‖(Submodule.span ℂ {H}).starProjection x‖^2 = ‖⟪H,x⟫_ℂ‖^2 / ‖H‖^2 := by
  by_cases hH : H = 0
  · simp [hH]
  have hp := norm_pos_iff.mpr hH
  rw [Submodule.starProjection_singleton, norm_smul, norm_div,
    RCLike.ofReal_eq_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  field_simp

end Dynamics

end Mbl.Limits
