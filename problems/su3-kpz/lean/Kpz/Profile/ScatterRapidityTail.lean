import Kpz.Profile.ScatterCellEnvelope

/-!
# Rapidity estimates for a common majorant

The square tail integrates to two. Both the mass outside a window
of radius R and the mass of any interval of radius 1/R are bounded
by 2/R.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Kpz.Profile.Scatter.Cell

variable {R : ℝ}

lemma tail_pos_axis (hR : 0 ≤ R) : (∫ v in Ioi R, tail v) = 1 / (1 + R) := by
  let g := fun v : ℝ => -(1 + v)⁻¹
  have hd (v) (hv : v ∈ Ici R) : HasDerivAt g (tail v) v := by
    have hp := hR.trans hv
    have hn : 1 + v ≠ 0 := by positivity
    rw [tail, abs_of_nonneg hp]
    exact ((((hasDerivAt_id' v).const_add 1).inv hn).neg).congr_deriv (by ring)
  have ht : Tendsto g atTop (𝓝 0) := by
    simpa [g] using
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).inv_tendsto_atTop.neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun v _ => (tail_pos v).le) ht
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp [g]

lemma tail_mass : (∫ v, tail v) = 2 := by
  have h₀ := tail_pos_axis (show (0 : ℝ) ≤ 0 by norm_num)
  have h := integral_comp_abs (f := tail)
  simp only [tail, abs_abs] at h h₀
  rw [h₀] at h
  simpa [tail] using h

lemma tail_integrable : Integrable tail := by
  by_contra h
  have g := integral_undef h
  rw [tail_mass] at g
  norm_num at g

lemma tail_large (hR : 0 < R) : (∫ v in {v | R < |v|}, tail v) ≤ 2 / R := by
  have he : {v : ℝ | R < |v|} = Iio (-R) ∪ Ioi R := by
    ext v
    change R < |v| ↔ v < -R ∨ R < v
    rw [abs_eq_max_neg, lt_max_iff]
    grind
  have h₁ : Disjoint (Iio (-R)) (Ioi R) := disjoint_left.mpr fun _ hx hy =>
    not_lt_of_ge (le_trans (neg_le_self hR.le) (le_of_lt hy)) hx
  have h₂ : (∫ v in Iic (-R), tail v) = ∫ v in Ioi R, tail v := by
    rw [← integral_comp_neg_Ioi]
    simp only [tail, abs_neg]
  rw [he, setIntegral_union h₁ measurableSet_Ioi tail_integrable.integrableOn
    tail_integrable.integrableOn, ← integral_Iic_eq_integral_Iio, h₂, tail_pos_axis hR.le,
    ← add_div, one_add_one_eq_two]
  exact div_le_div_of_nonneg_left (by norm_num) hR (by linarith)

lemma tail_interval (hR : 0 < R) (a : ℝ) :
    (∫ v in {v | |a - v| < 1 / R}, tail v) ≤ 2 / R := by
  have he : {v : ℝ | |a - v| < 1 / R} = Ioo (a - 1 / R) (a + 1 / R) := by
    ext v
    rw [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he]
  refine (integral_mono tail_integrable.integrableOn (integrable_const (1 : ℝ))
    (fun v => tail_le v)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [show 0 < 1 / R by positivity]),
    smul_eq_mul]
  ring

end Kpz.Profile.Scatter.Cell
