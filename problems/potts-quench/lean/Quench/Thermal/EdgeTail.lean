module

public import Quench.Thermal.Edge
public import Quench.Thermal.AgeLong

/-!
# The excess near a light-cone edge

At large delay the interior density is almost constant after
removing its exponential decay. The correction at distance y
from either edge is positive, integrable and exponentially small
for y at least one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def edgeExcess (x y : ℝ) := (1-exp (-y))^(-x) - 1

theorem edge_base (hy : 0 < y) : 0 < 1-exp (-y) ∧ 1-exp (-y) < 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)),sub_lt_self _ (exp_pos _)⟩

theorem edge_positive (hx : 0 < x) (hy : 0 < y) : 0 < edgeExcess x y := by
  have h := edge_base hy
  exact sub_pos.mpr (one_lt_rpow_of_pos_of_lt_one_of_neg h.1 h.2 (neg_lt_zero.mpr hx))

theorem edge_antitone (hx : 0 < x) (hu : 0 < u) (hv : u ≤ v) :
    edgeExcess x v ≤ edgeExcess x u := by
  unfold edgeExcess
  have h := rpow_le_rpow_of_nonpos (edge_base hu).1
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hv)) 1) (neg_nonpos.mpr hx.le)
  linarith

theorem edge_comparison (hx : x < 1) (hy : 0 < y) :
    edgeExcess x y ≤ exp (-y) * (1-exp (-y))^(-x) := by
  have h := edge_base hy
  have hh := rpow_le_rpow_of_exponent_ge h.1 h.2.le (show -1 ≤ -x by linarith)
  rw [rpow_neg_one] at hh
  have hs := mul_le_mul_of_nonneg_right hh h.1.le
  rw [inv_mul_cancel₀ h.1.ne'] at hs
  unfold edgeExcess
  linarith

theorem edge_shape (hx : x < 1) (hy : 0 < y) :
    edgeExcess x y ≤ shape x y := by
  rw [shape_eq x hy]
  refine (edge_comparison hx hy).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg (edge_base hy).1.le _))
  nlinarith

theorem edge_small (hx : x < 1) (hy : 1 ≤ y) :
    edgeExcess x y ≤ 2*exp (-y) := by
  have hp := zero_lt_one.trans_le hy
  have h := edge_base hp
  have hh := rpow_le_rpow_of_exponent_ge h.1 h.2.le (show -1 ≤ -x by linarith)
  rw [rpow_neg_one] at hh
  refine (edge_comparison hx hp).trans ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left (hh.trans ?_) (exp_pos _).le
  have h₁ : exp (-y) ≤ 1/2 := by
    rw [exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [add_one_le_exp y]
  rw [inv_le_iff_one_le_mul₀ h.1]
  linarith

theorem edge_measurable (x : ℝ) : Measurable (edgeExcess x) := by
  unfold edgeExcess
  fun_prop

theorem edge_integrable (hx : 0 < x) (hx' : x < 1) :
    IntegrableOn (edgeExcess x) (Ioi 0) := by
  refine (shape_integrable hx hx').mono' (edge_measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_of_nonneg (edge_positive hx hy).le]
  exact edge_shape hx' hy

theorem edge_tail (hx : 0 < x) (hx' : x < 1) (ht : 1 ≤ t) :
    (∫ y in Ioi t, edgeExcess x y) ≤ 2*exp (-t) := by
  have hi := (edge_integrable hx hx').mono_set (Ioi_subset_Ioi (zero_le_one.trans ht))
  have h := integral_mono_ae hi ((decay_integrable one_pos t).const_mul 2)
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
      simpa [decay] using edge_small hx' (ht.trans (mem_Ioi.mp hy).le))
  simpa [integral_const_mul,decay_integral one_pos,show decay 1 t = exp (-t) by simp [decay]]
    using h

end Quench.Thermal
end
