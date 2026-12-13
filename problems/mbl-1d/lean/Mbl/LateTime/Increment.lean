module

public import Mbl.LateTime.Characters
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform increments of phase

Subtracting half a turn from independent uniform points of the unit
interval gives a centered direction in the cube. Its projection to
the torus has Haar law, and exponential moments of linear functions of
the direction are controlled by the Euclidean norm of the coefficients.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory UnitAddTorus Finset
open scoped unitInterval

namespace Mbl.LateTime

def centeredTurn (t : I) := (t:ℝ) - 1/2

lemma centeredTurn_continuous : Continuous centeredTurn := continuous_subtype_val.sub continuous_const

lemma centeredTurn_mean : (∫ t : I, centeredTurn t) = 0 := by
  have hs := integral_map (μ := volume) unitInterval.measurePreserving_symm.measurable.aemeasurable
    centeredTurn_continuous.aestronglyMeasurable
  rw [unitInterval.measurePreserving_symm.map_eq] at hs
  have hn (t : I) : centeredTurn (σ t) = -centeredTurn t := by
    rw [centeredTurn, centeredTurn, unitInterval.coe_symm_eq]
    ring
  simp_rw [hn, integral_neg] at hs
  linarith

lemma centeredTurn_exp (a : ℝ) :
    (∫ t : I, Real.exp (a * centeredTurn t)) ≤ Real.exp (a^2 / 8) := by
  have hb : ∀ᵐ t : I, centeredTurn t ∈ Set.Icc (-1/2:ℝ) (1/2) :=
    ae_of_all _ fun t => by
      unfold centeredTurn
      constructor <;> linarith [t.property.1, t.property.2]
  have hh := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    centeredTurn_continuous.measurable.aemeasurable hb centeredTurn_mean).mgf_le a
  norm_num [mgf, Real.norm_eq_abs] at hh
  convert hh using 2
  ring

private lemma centeredTurn_preserving :
    MeasurePreserving (fun t : I => ((centeredTurn t : ℝ) : UnitAddCircle)) volume
      AddCircle.haarAddCircle := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  have hh := (measurePreserving_add_right AddCircle.haarAddCircle
    ((-(1/2:ℝ)) : UnitAddCircle)).comp (h.comp unitInterval.measurePreserving_coe)
  simpa only [Function.comp_def, centeredTurn, sub_eq_add_neg, AddCircle.coe_add] using! hh

variable {ι : Type*}

/-- The displacement after moving with velocity z for time t, in turns. -/
def turns (t : ℝ) (z : ι → ℝ) : UnitAddTorus ι := fun i => ((t * z i : ℝ) : UnitAddCircle)

lemma turns_zero (z : ι → ℝ) : turns 0 z = 0 := by
  ext i
  simp [turns]

lemma turns_add (t u : ℝ) (z : ι → ℝ) : turns (t+u) z = turns t z + turns u z := by
  ext i
  simp [turns, add_mul]

lemma turns_continuous {X : Type*} [TopologicalSpace X] {t : X → ℝ} {z : X → ι → ℝ}
    (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun x => turns (t x) (z x)) := by
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (ht.mul ((continuous_apply i).comp hz))

def velocity (u : ι → I) (i : ι) : ℝ := centeredTurn (u i)

lemma velocity_continuous : Continuous (velocity (ι := ι)) :=
  continuous_pi fun i => centeredTurn_continuous.comp (continuous_apply i)

variable [Fintype ι]

lemma velocity_preserving :
    MeasurePreserving (fun u : ι → I => turns 1 (velocity u)) volume (haar ι) := by
  rw [show (fun u : ι → I => turns 1 (velocity u)) =
      (fun u i => ((centeredTurn (u i) : ℝ) : UnitAddCircle)) by
    funext u i
    simp [turns, velocity]]
  exact measurePreserving_pi (fun _ : ι => (volume : Measure I))
      (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (f := fun _ t => ((centeredTurn t : ℝ) : UnitAddCircle)) (fun _ => centeredTurn_preserving)

theorem uniform_increment (x : UnitAddTorus ι) {f : UnitAddTorus ι → ℝ} (hf : Continuous f) :
    (∫ u : ι → I, f (x + turns 1 (velocity u))) = ∫ y, f y ∂haar ι := by
  have h := (measurePreserving_add_left (haar ι) x).comp velocity_preserving
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

theorem velocity_exp (a : ι → ℝ) :
    (∫ u : ι → I, Real.exp (∑ i, a i * velocity u i)) ≤
      Real.exp ((∑ i, a i ^ 2) / 8) := by
  simp_rw [velocity, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun i t => Real.exp (a i * centeredTurn t)),
    Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => centeredTurn_exp (a i))

end Mbl.LateTime
