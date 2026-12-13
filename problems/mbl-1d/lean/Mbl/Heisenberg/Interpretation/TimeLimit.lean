module

public import Mbl.Heisenberg.Interpretation.ThermalLimits
public import Mbl.Counting.Escape.Sliding

/-!
# The long-time limit after the volume limit

A long interval can be split into translates of a shorter one and a
remainder. The resulting comparison of memory measurements is uniform
over the Hilbert space, so it passes to the infinite line before we let
time tend to infinity.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Mbl.Counting Mbl.Limits
open scoped Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Dynamics E) (x : E) {S T : ℝ}

private lemma translated_integral (hS : 0 < S) (a : ℝ) :
    ‖∫ t in a..a+S, D.U t x‖ = S * ‖D.mean 0 S x‖ := by
  have h := congrArg norm (Escape.translate_mean D x a S)
  rw [LinearIsometryEquiv.norm_map, Dynamics.mean, add_sub_cancel_left,
    norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hS] at h
  rw [← h, mul_inv_cancel_left₀ hS.ne']

private lemma copies (hS : 0 < S) (n : ℕ) :
    ‖∫ t in (0:ℝ)..(n:ℝ)*S, D.U t x‖ ≤ (n:ℝ)*S * ‖D.mean 0 S x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
      ((D.continuous x).intervalIntegrable 0 ((n:ℝ)*S))
      ((D.continuous x).intervalIntegrable _ _),add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (translated_integral D x hS _).le)

private lemma split_window (hx : ‖x‖ ≤ 1) (hS : 0 < S) (hT : 0 < T) :
    ‖D.mean 0 T x‖ ≤ ‖D.mean 0 S x‖ + S/T := by
  let n := ⌊T/S⌋₊
  have hn : (n:ℝ)*S ≤ T := (le_div_iff₀ hS).mp (Nat.floor_le (by positivity))
  have hr : T < ((n:ℝ)+1)*S := (div_lt_iff₀ hS).mp (Nat.lt_floor_add_one _)
  have hv := D.integral_bound ((n:ℝ)*S) T x
  rw [abs_of_nonneg (sub_nonneg.mpr hn)] at hv
  have hu := hv.trans (mul_le_of_le_one_left (sub_nonneg.mpr hn) hx)
  rw [Dynamics.mean, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT,
    inv_mul_le_iff₀ hT, mul_add, mul_div_cancel₀ _ hT.ne',
    ← intervalIntegral.integral_add_adjacent_intervals
      ((D.continuous x).intervalIntegrable 0 ((n:ℝ)*S))
      ((D.continuous x).intervalIntegrable _ _)]
  exact (norm_add_le _ _).trans (add_le_add ((copies D x hS n).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (hu.trans (by linarith)))

private lemma square_compare (hx : ‖x‖^2 ≤ 1) (hS : 0 < S) (hT : 0 < T) :
    ‖D.mean 0 T x‖^2 ≤ ‖D.mean 0 S x‖^2 + 2*S/T := by
  have hx' : ‖x‖ ≤ 1 := by nlinarith
  have ha := (D.mean_bound hT x).trans hx'
  have hb := (D.mean_bound hS x).trans hx'
  have hd := sub_le_iff_le_add'.mpr (split_window D x hx' hS hT)
  have he := mul_le_mul_of_nonneg_right hd
    (add_nonneg (norm_nonneg (D.mean 0 T x)) (norm_nonneg (D.mean 0 S x)))
  have hf := mul_le_mul_of_nonneg_left (add_le_add ha hb) (div_nonneg hS.le hT.le)
  rw [mul_div_assoc]
  linarith only [he.trans hf]

end

variable {W β S T : ℝ} {ω : ℤ → ℝ}

/-- The error is uniform in the temperature, fields and volume. -/
theorem thermal_window_compare (W β : ℝ) (ω : ℤ → ℝ) (Λ : Finset ℤ)
    (hS : 0 < S) (hT : 0 < T) :
    triangular (Thermal.finite Λ W ω β) T ≤ triangular (Thermal.finite Λ W ω β) S + 2*S/T := by
  have hh := H_selfAdjoint Λ W ω
  simp only [Thermal.finite,Thermal.correlation_eq hh (Z_selfAdjoint _ _),
    Block.triangular_mean]
  exact square_compare _ _ (Thermal.vector_spin_le W β Λ ω) hS hT

/-- The limit of triangular windows equals their infimum even if the
measurement is not monotone in the length of the time window. -/
theorem window_limit {f : ℝ → ℝ} (hn : ∀ T : ℝ, 0 < T → 0 ≤ f T)
    (hc : ∀ S T : ℝ, 0 < S → 0 < T → f T ≤ f S + 2*S/T) :
    Tendsto f atTop (𝓝 (sInf (f '' Set.Ioi 0))) := by
  have he : (f '' Set.Ioi 0).Nonempty := ⟨f 1,1,zero_lt_one,rfl⟩
  have hb : BddBelow (f '' Set.Ioi 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hn t ht
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (csInf_le hb ⟨t,ht,rfl⟩)
  obtain ⟨_,⟨S,hS,rfl⟩,hi⟩ := exists_lt_of_csInf_lt he ha
  have hu := (tendsto_const_nhds (x := 2*S)).div_atTop (tendsto_id (α := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually (gt_mem_nhds
    (sub_pos.mpr hi))] with t ht ht'
  change 2*S/t < a - f S at ht'
  exact (hc S t hS ht).trans_lt (by linarith)

/-- Almost surely, simultaneously at every finite inverse temperature,
the thermodynamic connected memory has a limit as T increases. -/
theorem thermal_plateau (W : ℝ) :
    ∀ᵐ ω ∂disorder, ∀ β : ℝ,
      let f := triangular (thermalCorr W ω β)
      Tendsto f atTop (𝓝 (sInf (f '' Set.Ioi 0))) := by
  filter_upwards [fields_bounded] with ω hω β
  apply window_limit fun T hT => (thermal_memory_unit W β zero_le_one hω hT).1
  intro S T hS hT
  exact le_of_tendsto_of_tendsto (thermal_memory_limit W β zero_le_one hω T)
    ((thermal_memory_limit W β zero_le_one hω S).add_const _) (Eventually.of_forall
      fun Λ => thermal_window_compare W β ω Λ hS hT)

end Mbl.Heisenberg
