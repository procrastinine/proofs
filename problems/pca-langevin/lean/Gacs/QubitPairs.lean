import Gacs.QubitWitness

/-!
# The two orders and the two sides of a commutator

The two overlapping interaction terms can act in either temporal
order. Their ordered integrals together occupy a square. We start
from the left and right singlet entries on this square and reduce
the four contributions to the integral with a known sign.
-/

noncomputable section
namespace Gacs.Critical.Witness

def square (w : ℝ → ℝ → ℝ) :=
  ∫ s in (0:ℝ)..threshold, ∫ t in (0:ℝ)..threshold, w s t

theorem reflect_first (w : ℝ → ℝ → ℝ) :
    square (fun s t => w (threshold-s) t) = square w := by
  simpa only [square,sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := threshold)
      (fun s => ∫ t in (0:ℝ)..threshold, w s t) threshold)

theorem reflect_second (w : ℝ → ℝ → ℝ) :
    square (fun s t => w s (threshold-t)) = square w := by
  unfold square
  simp_rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem add_square {v w : ℝ → ℝ → ℝ}
    (hv : Continuous v.uncurry) (hw : Continuous w.uncurry) :
    square (fun s t => v s t + w s t) = square v + square w := by
  have h {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry) (s : ℝ) :
      IntervalIntegrable (u s) MeasureTheory.volume 0 threshold := by
    have a := hu.comp (show Continuous (fun t : ℝ => (s,t)) by fun_prop)
    exact a.intervalIntegrable _ _
  have k {u : ℝ → ℝ → ℝ} (hu : Continuous u.uncurry) :
      IntervalIntegrable (fun s => ∫ t in (0:ℝ)..threshold, u s t)
        MeasureTheory.volume 0 threshold :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := u) (μ := MeasureTheory.volume) hu 0 threshold).intervalIntegrable _ _
  have eq (s : ℝ) := intervalIntegral.integral_add (h hv s) (h hw s)
  unfold square
  simp_rw [eq]
  exact intervalIntegral.integral_add (k hv) (k hw)

def same (l : ℕ) (s t : ℝ) := f s ^ l * f t ^ l * f (threshold - |s-t|)
def mixed (l : ℕ) (s t : ℝ) := f s ^ l * f t ^ l * ((-1)^l * f |s+t-threshold|)

/-- The two terms on the same side and the two terms on opposite sides.
At the threshold the one-hit entries are `f (threshold-s)` and `-f s`. -/
def pair (l : ℕ) (s t : ℝ) :=
  (f (threshold-s)^l * f (threshold-t)^l + (-f s)^l * (-f t)^l) *
      f (threshold - |s-t|) +
  (f (threshold-s)^l * (-f t)^l + (-f s)^l * f (threshold-t)^l) * f |s-t|

theorem pair_terms (l : ℕ) (s t : ℝ) :
    pair l s t = (same l (threshold-s) (threshold-t) + same l s t) +
      (mixed l (threshold-s) t + mixed l s (threshold-t)) := by
  have h : (-1:ℝ)^l * (-1:ℝ)^l = 1 := by rw [← mul_pow]; norm_num
  have e (x : ℝ) : (-f x)^l = (-1)^l * f x ^ l := by rw [← mul_pow,neg_one_mul]
  unfold pair same mixed
  rw [show threshold-s-(threshold-t) = -(s-t) by ring,
    show threshold-s+t-threshold = -(s-t) by ring,
    show s+(threshold-t)-threshold = s-t by ring, abs_neg,e s,e t]
  rw [mul_mul_mul_comm ((-1:ℝ)^l) (f s ^ l) ((-1:ℝ)^l) (f t ^ l), h]
  ring

theorem reflected_sum {a b : ℝ → ℝ → ℝ} (ha : Continuous a.uncurry)
    (hb : Continuous b.uncurry) :
    square (fun s t => (a (threshold-s) (threshold-t) + a s t) +
      (b (threshold-s) t + b s (threshold-t))) =
    2 * square (fun s t => a s t + b s t) := by
  have ha' : Continuous (Function.uncurry (fun s t : ℝ => a (threshold-s) (threshold-t))) :=
    ha.comp (show Continuous (fun x : ℝ × ℝ => (threshold-x.1,threshold-x.2)) by fun_prop)
  have hb' : Continuous (Function.uncurry (fun s t : ℝ => b (threshold-s) t)) :=
    hb.comp (show Continuous (fun x : ℝ × ℝ => (threshold-x.1,x.2)) by fun_prop)
  have hb'' : Continuous (Function.uncurry (fun s t : ℝ => b s (threshold-t))) :=
    hb.comp (show Continuous (fun x : ℝ × ℝ => (x.1,threshold-x.2)) by fun_prop)
  rw [add_square (v := fun s t => a (threshold-s) (threshold-t) + a s t)
    (w := fun s t => b (threshold-s) t + b s (threshold-t)) (ha'.add ha) (hb'.add hb''),
    add_square ha' ha, add_square hb' hb'', add_square ha hb]
  rw [reflect_first (fun s t => a s (threshold-t)), reflect_second a,
    reflect_first b, reflect_second b]
  ring

theorem pair_integral (l : ℕ) : square (pair l) = coefficient l := by
  have ha : Continuous (same l).uncurry := by
    unfold Function.uncurry same f
    fun_prop
  have hb : Continuous (mixed l).uncurry := by
    unfold Function.uncurry mixed f
    fun_prop
  have eq : kernel l = fun s t => same l s t + mixed l s t := by
    ext s t
    rw [kernel,same,mixed,mul_add]
  unfold coefficient
  rw [eq,show pair l = _ from funext (fun s => funext (pair_terms l s))]
  exact reflected_sum ha hb

theorem pair_sign (l : ℕ) : 0 < (-1)^l * square (pair l) := by
  rw [pair_integral]
  exact sign l

/-- The two second moments needed for the threshold matching calculation. -/
theorem shared_edge (r x y z : ℝ) :
    let a := fun v : ℝ => r * (1-v)/2;
    let b := fun v : ℝ => r * (1+v)/2;
    -a z * (a x * b y + b x * a y) + b z * (a x * a y + b x * b y) =
      r^3 * (z + x*y) / 2 := by
  dsimp
  ring

theorem repeated_edge (r z : ℝ) :
    2*((r*(1+z)/2)^2 - (r*(1-z)/2)^2) = 2*r^2*z := by ring

end Gacs.Critical.Witness
