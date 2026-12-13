module

public import Kpz.Profile.WaveSchurRay

/-!
# The two moving coordinates and their limiting equations
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)


def left (i : ι) (n : ℕ) := (A.grid i).X n (B.t i)
def right (i : ι) (n : ℕ) := (A.grid i).Y n (B.t i)
def U := A.profile B.left
def V := A.profile B.right

lemma bounds (i : ι) (n : ℕ) :
    0 ≤ B.right i n ∧ B.right i n ≤ B.left i n :=
  ⟨((A.grid i).coords_nonneg n _).2,(A.grid i).order (B.nonneg i) n⟩

lemma bounded_left : A.Bounded B.left := by
  intro x
  refine ⟨exp (cap y*(|x|+1)/2), fun n hn => ?_⟩
  filter_upwards [hn.bound,B.eventually_bounded] with i hi hbound
  have hb := B.bounds i (n i)
  rw [abs_of_nonneg (hb.1.trans hb.2)]
  exact (A.grid i).coordinate_bound hbound (by positivity)
    ((le_abs_self _).trans hi.le)

lemma bounded_right : A.Bounded B.right := by
  intro x
  obtain ⟨b,hb⟩ := B.bounded_left x
  refine ⟨b,fun n hn => ?_⟩
  filter_upwards [hb n hn] with i hi
  have h := B.bounds i (n i)
  rw [abs_of_nonneg h.1]
  exact h.2.trans ((le_abs_self _).trans hi)

lemma left_step (i : ι) (n : ℕ) :
    (exp (B.t i)-1)/(A.grid i).h * B.left i n +
    (A.grid i).q (n+1)*(exp (B.t i))⁻¹ * B.right i n +
    (1-(A.grid i).r n)/(A.grid i).h * B.left i (n+1) = A.derivative B.left i n := by
  unfold derivative left right
  have hh := (A.grid i).pos
  rw [eq_div_iff hh.ne',add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne',
    div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne']
  have hs := ((A.grid i).transfers n (B.t i)).1
  rw [← (A.grid i).coefficient (n+1)] at hs
  linear_combination -hs

lemma right_step (i : ι) (n : ℕ) :
    ((exp (B.t i))⁻¹-1)/(A.grid i).h * B.right i n +
    (A.grid i).q (n+1)*exp (B.t i) * B.left i n +
    (1-(A.grid i).r n)/(A.grid i).h * B.right i (n+1) = A.derivative B.right i n := by
  unfold derivative right left
  have hh := (A.grid i).pos
  rw [eq_div_iff hh.ne',add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne',
    div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne']
  have hs := ((A.grid i).transfers n (B.t i)).2
  rw [← (A.grid i).coefficient (n+1)] at hs
  linear_combination -hs

lemma off_forward :
    A.Shows (fun i n => (A.grid i).q (n+1) * (exp (B.t i))⁻¹) A.Q := by
  simpa only [mul_one] using A.limits_q.next.mul (Shows.constant B.inverse)

lemma off_backward :
    A.Shows (fun i n => (A.grid i).q (n+1) * exp (B.t i)) A.Q := by
  simpa only [mul_one] using A.limits_q.next.mul (Shows.constant B.exponential)

theorem left_limit : A.Shows B.left B.U :=
  compact B.bounded_left ((((B.drift_forward.bound.mul B.bounded_left).add
    (B.off_forward.bound.mul B.bounded_right)).add
    ((radius_limit A).bound.mul B.bounded_left.next)).congr B.left_step)

theorem right_limit : A.Shows B.right B.V :=
  compact B.bounded_right ((((B.drift_backward.bound.mul B.bounded_right).add
    (B.off_backward.bound.mul B.bounded_left)).add
    ((radius_limit A).bound.mul B.bounded_right.next)).congr B.right_step)

theorem first (s : ℝ) : HasDerivAt B.U (y*B.U s/2 + A.Q s*B.V s) s := by
  apply differentiates (G:=fun x => y*B.U x/2 + A.Q x*B.V x) B.left_limit _ s
  exact (((B.drift_forward.mul B.left_limit).add (B.off_forward.mul B.right_limit)).add
    ((radius_limit A).mul B.left_limit.next)).congr B.left_step (by intro x; ring)

theorem second (s : ℝ) : HasDerivAt B.V (A.Q s*B.U s - y*B.V s/2) s := by
  apply differentiates (G:=fun x => A.Q x*B.U x - y*B.V x/2) B.right_limit _ s
  exact (((B.drift_backward.mul B.right_limit).add (B.off_backward.mul B.left_limit)).add
    ((radius_limit A).mul B.right_limit.next)).congr B.right_step (by intro x; ring)

theorem growth (s : ℝ) : B.U s ≤ exp (s*y/2-y^3/6) := by
  have ht := A.atSite_track s
  have hh := (((ht.mul B.limit).div_const 2).sub ((B.limit.pow 3).div_const 6))
  exact le_of_tendsto_of_tendsto (B.left_limit _ _ ht)
    (continuous_exp.continuousAt.tendsto.comp hh)
    (.of_forall fun i => (A.grid i).sharp (B.nonneg i) _)

end Ray

end Kpz.Profile.Schur
