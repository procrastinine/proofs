module

public import Quench.Thermal.AgeLong
public import Quench.Thermal.Edge

/-!
# The response to a point source

Translate the integration variable so the delay starts at zero.
The product at a nonzero separation is bounded by the density at
the origin, which is integrable when twice the dimension is below
one. This gives continuity even at the boundary of the cone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


/-- The variables are signed separation and age in thermal units. -/
def pointProfile (x : ℝ) (p : ℝ × ℝ) :=
  2 / mass x ^ 2 * ∫ u in Ioi (max |p.1| |p.2|), (2*(cosh u - cosh p.1))^(-x)

def pointShift (x : ℝ) (p : ℝ × ℝ) (s : ℝ) :=
  shape x (max |p.1| |p.2| + s + p.1) * shape x (max |p.1| |p.2| + s - p.1)

theorem shape_sq (x : ℝ) (hu : 0 < u) : shape x u * shape x u = shape (2*x) u := by
  rw [shape,shape,← rpow_add (mul_pos zero_lt_two (sinh_pos_iff.mpr (half_pos hu)))]
  congr 1
  ring

theorem shape_continuous {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (x : ℝ) (hf : Continuous f) (hp : ∀ p, 0 < f p) :
    Continuous (fun p => shape x (f p)) := by
  refine Continuous.rpow_const (by fun_prop) fun p => .inl ?_
  exact (mul_pos zero_lt_two (sinh_pos_iff.mpr (half_pos (hp p)))).ne'

theorem shift_arguments (p : ℝ × ℝ) (s : ℝ) :
    s ≤ max |p.1| |p.2| + s + p.1 ∧ s ≤ max |p.1| |p.2| + s - p.1 := by
  have h := abs_le.mp (le_max_left |p.1| |p.2|)
  constructor <;> linarith [h.1,h.2]

theorem pointShift_pos (x : ℝ) (p : ℝ × ℝ) (hu : 0 < u) : 0 < pointShift x p u :=
  mul_pos (shape_pos x (hu.trans_le (shift_arguments p u).1))
    (shape_pos x (hu.trans_le (shift_arguments p u).2))

theorem pointShift_bound (hx : 0 < x) (p : ℝ × ℝ) (hu : 0 < u) :
    ‖pointShift x p u‖ ≤ shape (2*x) u := by
  have h := shift_arguments p u
  rw [norm_of_nonneg (pointShift_pos x p hu).le,← shape_sq x hu]
  exact mul_le_mul (shape_anti hx hu h.1) (shape_anti hx hu h.2)
    (shape_pos x (hu.trans_le h.2)).le (shape_pos x hu).le

theorem point_shift (x : ℝ) (p : ℝ × ℝ) :
    pointProfile x p = 2 / mass x ^ 2 * ∫ s in Ioi (0:ℝ), pointShift x p s := by
  rw [pointProfile,translate_tail]
  refine congrArg (2/mass x^2 * ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro s hs
  exact (shape_product x (q := (p.1,max |p.1| |p.2| + s))
    ((le_max_left _ _).trans_lt (lt_add_of_pos_right _ hs))).symm

theorem pointShift_integrable (hx : 0 < x) (hx' : 2*x < 1) (p : ℝ × ℝ) :
    IntegrableOn (pointShift x p) (Ioi 0) :=
  (shape_integrable (by positivity) hx').mono'
    (by unfold pointShift shape; fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => pointShift_bound hx p hs)

theorem point_continuous (hx : 0 < x) (hx' : 2*x < 1) : Continuous (pointProfile x) := by
  rw [funext (point_shift x)]
  refine continuous_const.mul (continuous_of_dominated
    (fun p => (pointShift_integrable hx hx' p).aestronglyMeasurable)
    (fun p => (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => pointShift_bound hx p hs)
    (shape_integrable (by positivity) hx') ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (shape_continuous x (by fun_prop) fun p => (mem_Ioi.mp hs).trans_le
    (shift_arguments p s).1).mul (shape_continuous x (by fun_prop) fun p =>
      (mem_Ioi.mp hs).trans_le (shift_arguments p s).2)

theorem point_pos (hx : 0 < x) (hx' : 2*x < 1) (p : ℝ × ℝ) : 0 < pointProfile x p := by
  rw [point_shift]
  refine mul_pos (div_pos zero_lt_two (sq_pos_of_pos (mass_pos hx (by linarith)))) ?_
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => (pointShift_pos x p hs).le)
    (pointShift_integrable hx hx' p)]
  have h : Ioi (0:ℝ) ⊆ Function.support (pointShift x p) :=
    fun _ hs => (pointShift_pos x p hs).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [Measure.restrict_apply_self]
  exact isOpen_Ioi.measure_pos _ nonempty_Ioi

theorem point_origin (hx : 0 < x) (hx' : 2*x < 1) :
    pointProfile x (0,0) = 2 / mass x ^ 2 * mass (2*x) := by
  rw [point_shift,← shape_integral (by positivity) hx']
  refine congrArg (2/mass x^2 * ·) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro s hs
  simp [pointShift,shape_sq x (mem_Ioi.mp hs)]

theorem point_plateau (x : ℝ) (ht : |t| ≤ |r|) : pointProfile x (r,t) = pointProfile x (r,0) := by
  simp [pointProfile,max_eq_left ht]

theorem point_even (x r t : ℝ) : pointProfile x (-r,t) = pointProfile x (r,t) := by
  simp [pointProfile,cosh_neg]

end Quench.Thermal
end
