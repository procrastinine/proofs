module

public import Quench.Thermal.Point

/-!
# Spatial Fourier transform of the point response

The joint law of displacement and delay gives a disintegration
in either direction. Taking the delay integral first gives the
response at a point. Its spatial cosine transform agrees with the
thermal momentum law, without an extra normalization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


open scoped ENNReal

def pointDensity (x κ t : ℝ) (q : ℝ × ℝ) :=
  contribution Prod.snd Prod.fst (κ,t) q * (wedge x q).toReal

theorem pointDensity_integrable (hx : 0 < x) (hx' : x < 1) (κ t : ℝ) :
    Integrable (pointDensity x κ t) ∧
    profile x (κ,t) = 2 * ∫ q, pointDensity x κ t q := by
  have _ := law_probability hx hx'
  let F := contribution (Prod.snd (α := ℝ) (β := ℝ)) Prod.fst (κ,t)
  have hm : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_const.mul measurable_fst).cos) measurable_const
  exact wedge_expectation hx hx' hm
    ((integrable_const (1:ℝ)).mono' (hm.comp coordinates_continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => contribution_bound _ _ _ _))

theorem point_density (hx : 0 < x) (hx' : x < 1) (κ r t : ℝ) :
    2 * (∫ u, pointDensity x κ t (r,u)) = cos (κ*r) * pointProfile x (r,t) := by
  rw [pointProfile,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases h : max |r| |t| < u
  · obtain ⟨hr,ht⟩ := max_lt_iff.mp h
    rw [indicator_of_mem (mem_Ioi.mpr h)]
    simp only [pointDensity,contribution,ite_eq_left ht,wedge,ite_eq_left hr]
    rw [ENNReal.toReal_ofReal (inside_pos hx hx' (q := (r,u)) hr).le,inside]
    dsimp only
    ring
  rw [indicator_of_notMem (show u ∉ Ioi (max |r| |t|) from h)]
  rcases not_and_or.mp (mt max_lt_iff.mpr h) with hr|ht
  · simp [pointDensity,wedge,hr]
  simp [pointDensity,contribution,ht]

theorem point_fourier (hx : 0 < x) (hx' : x < 1) (κ t : ℝ) :
    Integrable (fun r => cos (κ*r)*pointProfile x (r,t)) ∧
    profile x (κ,t) = ∫ r, cos (κ*r)*pointProfile x (r,t) := by
  obtain ⟨hi,he⟩ := pointDensity_integrable hx hx' κ t
  rw [← funext (fun r => point_density hx hx' κ r t)]
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  rw [he,integral_const_mul]
  erw [integral_prod _ hi]

theorem point_integrable (hx : 0 < x) (hx' : x < 1) (t : ℝ) :
    Integrable (fun r => pointProfile x (r,t)) := by
  simpa using (point_fourier hx hx' 0 t).1

theorem point_mass (hx : 0 < x) (hx' : x < 1) :
    (∫ r, pointProfile x (r,0)) = 1 := by
  simpa [profile_origin hx hx'] using (point_fourier hx hx' 0 0).2.symm

end Quench.Thermal
end
