module

public import Kpz.Profile.WaveSquareColumnLimit

/-!
# Right differentiation of the Hilbert–Schmidt correction
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

variable {x : ℝ → Columns} {D : Op Space} {t T C : ℝ}

section

variable (hc : 0 ≤ C)
    (h : ∀ r ∈ Ioc (0:ℝ) 1, ‖ideal.op (x (t+r^2)-x t)-r^2 • D‖ ≤ C*r^3)
    (he : ∀ r ∈ Icc (0:ℝ) 1, ∀ j : ℤ, ‖x (t+r^2) j‖ ≤ C*(0.95:ℝ)^(4*j.natAbs))

include h in
private lemma slope_error {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (j : ℤ) :
    ‖slope x t (t+r^2) j - D (basis j)‖ ≤ C*r := by
  have hu := (column_op_bound _ j).trans (h r hr)
  rw [sub_apply,ideal_basis,smul_apply] at hu
  have hp := hr.1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← norm_smul_of_nonneg (sq_nonneg r),slope_def_module,add_sub_cancel_left,
    lp.coeFn_smul,Pi.smul_apply,smul_sub,smul_inv_smul₀ (by positivity : r^2 ≠ 0)]
  exact hu.trans_eq (by ring)

include hc he in
private lemma slope_tail {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {j : ℤ}
    (hq : columnDecay j ≤ r) : ‖slope x t (t+r^2) j‖ ≤ 2*C*columnDecay j := by
  have h₀ := he 0 (by simp) j
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at h₀
  have hp := hr.1
  have hx := he r ⟨hr.1.le,hr.2⟩ j
  rw [slope_def_module,add_sub_cancel_left,lp.coeFn_smul,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (r^2)⁻¹),inv_mul_le_iff₀ (by positivity),
    lp.coeFn_sub,Pi.sub_apply]
  have hj : (0.95:ℝ)^(4*j.natAbs) ≤ r^2 * columnDecay j := by
    rw [mul_comm (4:ℕ),pow_mul]
    have hs := pow_le_pow_of_le_one (columnDecay_pos j).le (columnDecay_unit j)
      (by decide : 3 ≤ (4:ℕ))
    rw [pow_succ] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (columnDecay_pos j).le hq 2) (columnDecay_pos j).le)
  exact (norm_sub_le _ _).trans (by linarith only [hx,h₀,mul_le_mul_of_nonneg_left hj hc])

include hc h he in
lemma derivative_column_bound (j : ℤ) : ‖D (basis j)‖ ≤ 3*C*columnDecay j := by
  have hr : columnDecay j ∈ Ioc (0:ℝ) 1 := ⟨columnDecay_pos j,columnDecay_unit j⟩
  have hs := slope_tail hc he hr (j:=j) le_rfl
  have hx := slope_error h hr j
  exact (norm_le_norm_sub_add _ _).trans (by rw [norm_sub_rev]; linarith only [hs,hx])

include hc h he in
theorem column_derivative :
    DifferentiableWithinAt ℝ x (Ici t) t := by
  have hd := derivative_column_bound hc h he
  have hu : Summable (fun j => ‖D (basis j)‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun j => pow_le_pow_left₀ (norm_nonneg _) (hd j) 2) (columnDecay_sum (3*C))
  let Z : Columns := ⟨fun j => D (basis j),square_summable hu⟩
  suffices hh : HasDerivWithinAt x Z (Ici t) t from hh.differentiableWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l := 𝓝[Ici t \ {t}] t
  have hl : Tendsto (fun u => √(u-t)) l (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (show l ≤ 𝓝 t from nhdsWithin_le_nhds)).sub_const t).sqrt
  have hr : ∀ᶠ u in l, √(u-t) ∈ Ioc (0:ℝ) 1 ∧ u = t + √(u-t)^2 := by
    filter_upwards [eventually_mem_nhdsWithin,hl.eventually_lt_const zero_lt_one] with u hu hh
    have hp : t < u := lt_of_le_of_ne hu.1 (Ne.symm hu.2)
    exact ⟨⟨sqrt_pos.mpr (sub_pos.mpr hp),hh.le⟩,by rw [sq_sqrt (sub_nonneg.mpr hp.le),
      add_sub_cancel]⟩
  refine tendsto_columns (C:=5*C) ?_ ?_
  · intro j
    have hb := hl.const_mul C
    rw [mul_zero] at hb
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hb
    filter_upwards [hr] with u hu
    rw [lp.coeFn_sub,Pi.sub_apply]
    exact (congrArg (fun r => ‖slope x t r j - D (basis j)‖) hu.2).trans_le (slope_error h hu.1 j)
  filter_upwards [hr] with u hu
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,hu.2]
  change ‖slope x t _ j - D (basis j)‖ ≤ _
  rcases le_total (columnDecay j) (√(u-t)) with hq|hq
  · apply (norm_sub_le _ _).trans
    linarith only [slope_tail hc he hu.1 hq,hd j]
  exact (slope_error h hu.1 j).trans (mul_le_mul (by linarith) hq (sqrt_nonneg _)
    (by positivity))

end

end Kpz.Profile.UniformColour.Certificate.Square.Circle
