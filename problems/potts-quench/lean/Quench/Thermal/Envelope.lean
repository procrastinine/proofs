module

public import Quench.Response.LatticeCells
public import Quench.Thermal.Product
public import Quench.Response.VagueSequence

/-!
# Integrable bounds for thermal lattice cells

The power at a coincident pair is split equally between space and
angle. Each exponent is then below one whenever the original power is
below two. The lattice regularization absorbs the cell displacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real Pointwise

namespace Quench.Thermal

def envelope (A c b n r θ : ℝ) :=
  A * Real.exp (-c*|r|) * min 1 (|r| + width θ + n⁻¹) ^ (-b)

def axisWeight (b c r : ℝ) := (1 + |r| ^ (-b/2)) * Real.exp (-c*|r|)

def spaceBound (A c b r : ℝ) := A * Real.exp c * axisWeight b c r

def angleBound (b θ : ℝ) := 1 + |width θ| ^ (-b/2)

variable {A c b n r θ : ℝ}

theorem axisWeight_pos (b c r : ℝ) : 0 < axisWeight b c r := by
  unfold axisWeight
  positivity

theorem spaceBound_pos (hA : 0 < A) (c b r : ℝ) : 0 < spaceBound A c b r :=
  mul_pos (mul_pos hA (Real.exp_pos _)) (axisWeight_pos _ _ _)

theorem angleBound_pos (b θ : ℝ) : 0 < angleBound b θ := by
  unfold angleBound
  positivity

theorem axisWeight_integrable (hb : b < 2) (hc : 0 < c) : Integrable (axisWeight b c) := by
  have h₁ : IntegrableOn (axisWeight b c) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := -b/2) (by linarith) (p := 1) one_pos hc
    have hi := (decay_integrable hc 0).add h
    exact hi.congr_fun (fun r hr => by
      simp only [axisWeight,abs_of_pos (mem_Ioi.mp hr),Real.rpow_one,decay,Pi.add_apply,
        add_mul,one_mul]) measurableSet_Ioi
  have h₂ : IntegrableOn (axisWeight b c) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr h₁
  have h₃ : IntegrableOn (axisWeight b c) (Iic 0) := by
    unfold axisWeight at h₂ ⊢
    simpa using h₂.comp_neg
  rw [← integrableOn_univ,← (Iic_union_Ici : Iic (0:ℝ) ∪ Ici 0 = univ)]
  exact h₃.union h₂

theorem spaceBound_integrable (A : ℝ) (hc : 0 < c) (hb : b < 2) :
    Integrable (spaceBound A c b) := (axisWeight_integrable hb hc).const_mul _

theorem angleBound_integrable (hb : b < 2) : Integrable (angleBound b) circle := by
  have hi := axisWeight_integrable hb one_pos
  have ht := ((hi.add (hi.comp_sub_left (2*π))).const_mul (Real.exp π)).integrableOn
    (s := Ioc 0 (2*π))
  refine ht.mono' (by apply Measurable.aestronglyMeasurable;unfold angleBound width;fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Real.norm_of_nonneg (angleBound_pos _ _).le]
  have hh : angleBound b θ ≤ Real.exp π * axisWeight b 1 (width θ) := by
    rw [axisWeight,neg_one_mul,← mul_assoc,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
    refine le_mul_of_one_le_right (angleBound_pos _ _).le (Real.one_le_exp_iff.mpr ?_)
    have hn : 0 ≤ width θ := by
      rcases le_total θ π with h|h
      · rw [width_left h];exact hθ.1.le
      · rw [width_right h];exact sub_nonneg.mpr hθ.2
    rw [abs_of_nonneg hn]
    linarith [width_le θ]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases le_total θ π with h|h
  · rw [width_left h]
    exact le_add_of_nonneg_right (axisWeight_pos _ _ _).le
  · rw [width_right h]
    exact le_add_of_nonneg_left (axisWeight_pos _ _ _).le

theorem power_split (hb : 0 ≤ b) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : u ≤ w) (h₂ : v ≤ w) :
    min 1 w ^ (-b) ≤ (1+u^(-b/2)) * (1+v^(-b/2)) := by
  rcases le_total 1 w with hw|hw
  · rw [min_eq_left hw,Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right hw,show -b = -b/2 + -b/2 by ring,Real.rpow_add (hu.trans_le h₁)]
  have hn : -b/2 ≤ 0 := by linarith
  have ha := Real.rpow_le_rpow_of_nonpos hu h₁ hn
  have hc := Real.rpow_le_rpow_of_nonpos hv h₂ hn
  have := hu.trans_le h₁
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · convert ha.trans (le_add_of_nonneg_left zero_le_one) using 1
    ring_nf
  · convert hc.trans (le_add_of_nonneg_left zero_le_one) using 1
    ring_nf

theorem envelope_cell (hA : 0 < A) (hc : 0 < c) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hr : r ≠ 0) (hθ : θ ∈ Ioo 0 (2*π)) :
    envelope A c b n (sitePoint n r) θ ≤ spaceBound A c b r * angleBound b θ := by
  have hn' : 0 < n := one_pos.trans_le hn
  have hp := width_pos hθ
  have hu := abs_le_sitePoint hn' r
  have he : Real.exp (-c*|sitePoint n r|) ≤ Real.exp c * Real.exp (-c*|r|) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hs : |r| ≤ |sitePoint n r| + 1 :=
      hu.trans (add_le_add le_rfl (inv_le_one_of_one_le₀ hn))
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hs := power_split hb (abs_pos.mpr hr) hp
    (w := |sitePoint n r| + width θ + n⁻¹) (by linarith)
    (by linarith [abs_nonneg (sitePoint n r),inv_pos.mpr hn'])
  rw [envelope,spaceBound,axisWeight,angleBound,abs_of_pos hp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hA.le) hs
    (by positivity) (by positivity)).trans_eq ?_
  ring

end Quench.Thermal
end
