module

public import Kpz.Profile.WaveSquareHilbert
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Hilbert–Schmidt convergence from a common exponential bound
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology lp

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

variable {x : ℝ → Columns} {D : Op Space} {t T C : ℝ}

def columnDecay (j : ℤ) := (0.95:ℝ)^j.natAbs

lemma columnDecay_pos (j : ℤ) : 0 < columnDecay j := by unfold columnDecay; positivity

lemma columnDecay_unit (j : ℤ) : columnDecay j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma columnDecay_sum (C : ℝ) : Summable (fun j => (C*columnDecay j)^2) := by
  have h := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.95^2) (by norm_num)).mul_left (C^2)
  simp only [columnDecay,mul_pow,← pow_mul,mul_comm _ (2:ℕ)] at *
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using h

lemma tendsto_columns {α : Type*} {l : Filter α} {f : α → Columns} {a : Columns}
    (h : ∀ j, Tendsto (fun u => ‖(f u - a) j‖) l (𝓝 0))
    (hb : ∀ᶠ u in l, ∀ j, ‖(f u - a) j‖ ≤ C*columnDecay j) : Tendsto f l (𝓝 a) := by
  have ht := tendsto_tsum_of_dominated_convergence (f:=fun u j => ‖(f u - a) j‖^2)
    (g:=fun _ => (0:ℝ)) (columnDecay_sum C)
    (fun j => by simpa only [zero_pow (by decide : 2 ≠ 0)] using (h j).pow 2)
    (hb.mono fun _ hu j => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hu j) 2)
  rw [tsum_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := ht.sqrt
  simp only [Real.sqrt_zero,Columns.sum_norm _ |>.tsum_eq,
    Real.sqrt_sq (norm_nonneg _)] at hs
  exact hs

lemma column_op_bound (A : Op Space) (j : ℤ) : ‖A (basis j)‖ ≤ ‖A‖ := by
  simpa only [basis.orthonormal.norm_eq_one,mul_one] using A.le_opNorm (basis j)

private lemma increment_column
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) 1,
      ‖ideal.op (x (t+r^2)-x t)‖ ≤ C*r)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) T) (huv : u ≤ v) (hv : v-u ≤ 1) (j : ℤ) :
    ‖(x v - x u) j‖ ≤ C*√(v-u) := by
  rcases huv.eq_or_lt with rfl|hl
  · simp
  have hr : √(v-u) ∈ Ioc (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr (sub_pos.mpr hl),sqrt_le_one.mpr hv⟩
  have he := h u hu _ hr
  rw [sq_sqrt (sub_nonneg.mpr huv),add_sub_cancel] at he
  rw [← ideal_basis]
  exact (column_op_bound _ _).trans he

theorem column_continuous (hc : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) 1, ‖ideal.op (x (t+r^2)-x t)‖ ≤ C*r)
    (he : ∀ t ∈ Icc (0:ℝ) T, ∀ j : ℤ, ‖x t j‖ ≤ C*(0.95:ℝ)^(4*j.natAbs)) :
    ContinuousOn x (Icc 0 T) := by
  intro t ht
  refine tendsto_columns (C:=2*C) ?_ ?_
  · intro j
    have hl := (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=t) (s:=Icc (0:ℝ) T))).sub_const t
    have ha := hl.abs
    rw [sub_self,abs_zero] at ha
    have hb := ha.sqrt.const_mul C
    rw [sqrt_zero,mul_zero] at hb
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hb
    filter_upwards [eventually_mem_nhdsWithin,ha.eventually_lt_const zero_lt_one] with u hu hh
    change |u-t| < 1 at hh
    change ‖(x u-x t) j‖ ≤ C*√|u-t|
    rcases le_total t u with htu|hut
    · rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hh ⊢
      exact increment_column h ht htu hh.le j
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hut)] at hh ⊢
    rw [lp.coeFn_sub,Pi.sub_apply,norm_sub_rev]
    exact increment_column h hu hut hh.le j
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply]
  have he' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.95) (by norm_num)
    (show j.natAbs ≤ 4*j.natAbs by omega)
  exact (norm_sub_le _ _).trans ((add_le_add (he u hu j) (he t ht j)).trans
    (by unfold columnDecay; linarith only [mul_le_mul_of_nonneg_left he' hc]))

end Kpz.Profile.UniformColour.Certificate.Square.Circle
