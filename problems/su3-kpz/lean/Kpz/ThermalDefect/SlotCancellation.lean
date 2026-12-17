import Kpz.ThermalDefect.SlotRate
import Kpz.ThermalState.FusionTable

/-!
# The relative scalar in the two branches

In the horizontal direction each physical factor uses the same two
arguments in either order. Subtracting the vertical expression
leaves one string of positive radii at the physical height.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}



open Kpz.Profile Kpz.Profile.Scatter
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  {a s b m : ℕ}

open Kpz.ThermalState.Fusion

namespace Slots

open Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
variable {k : ℕ} {site i : RowIndex k} {z : ℂ}


def topMean (b m a s : ℕ) (z : ℂ) := slots (phaseDerivative z) a s b m

lemma phase_shift (z : ℂ) (h : ℝ) :
    phaseDerivative (z+tip) h = phaseDerivative z (h+1/2) ∧
    phaseDerivative (z-tip) h = phaseDerivative z (h-1/2) := by
  unfold phaseDerivative tip
  push_cast
  constructor <;> congr 1 <;> ring

lemma horizontal_scalar (b m a s : ℕ) (z : ℂ) :
    topMean b m a (s+1) (z+tip) + topMean b m a (s+1) (z-tip) =
      topMean b m a s z + topMean b m a (s+2) z := by
  unfold topMean slots
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [(phase_shift _ _).1,(phase_shift _ _).2]
  unfold position
  by_cases h : r < a
  · simp only [h,ite_true]
    rw [add_comm]
    push_cast
    congr 2 <;> ring
  simp only [h,ite_false]
  push_cast
  congr 2 <;> ring

lemma bottom_scalar (b m a : ℕ) (z : ℂ) :
    topMean b m (a+1) 0 (z+tip) + topMean b m (a+1) 0 (z-tip) =
      topMean b m a 0 z + topMean b m (a+2) 0 z := by
  unfold topMean slots
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [(phase_shift _ _).1,(phase_shift _ _).2, add_comm]
  simp only [position,Nat.cast_zero,ite_self]
  push_cast
  congr 2 <;> ring

lemma slotLog_mean (a s b m : ℕ) (hz : z.re ≠ 0) :
    Complex.I * slotLog a s b m z = topMean b m a s z :=
  topPolynomial_log a s b m hz

lemma slotLog_shift (a s b m : ℕ) (hz : z.re ≠ 0) :
    slotLog a (s+1) b m (z+tip) + slotLog a (s+1) b m (z-tip) =
      slotLog a s b m z + slotLog a (s+2) b m z := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_add,mul_add,slotLog_mean _ _ _ _ (by simpa [tip] using hz),
    slotLog_mean _ _ _ _ (by simpa [tip] using hz),slotLog_mean _ _ _ _ hz,
    slotLog_mean _ _ _ _ hz,horizontal_scalar]

def residue (b m a s : ℕ) (z : ℂ) :=
  if b = a+1 then
    ∑ r ∈ range (min (s+1) m), pairPhase (distance (s+1) m r) z else 0

lemma scalar_difference (a s b m : ℕ) (hz : z.re ≠ 0) :
    (slotLog (a+2) (s+1) b m z + slotLog a (s+1) b m z) -
    (slotLog (a+1) (s+2) b m z + slotLog (a+1) s b m z) =
      Complex.I * residue b m a s z := by
  have hs := slot_source (phaseDerivative z) (fun _ => 0) a s b m
  simp only [add_zero,boundaryDifference] at hs
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_sub,mul_add,mul_add]
  simp only [slotLog_mean _ _ _ _ hz,topMean,residue,pairPhase]
  rw [← hs]
  ring


lemma residue_analytic (b m a s : ℕ) (z : ℂ) (hz : z.im = 0) :
    AnalyticAt ℂ (residue b m a s) z := by
  unfold residue
  by_cases h : b = a+1
  · simp only [h,ite_true]
    apply Finset.analyticAt_fun_sum
    intro r _
    have hr := distance_pos (s+1) m r
    exact (phase_regular z _ (by rw [hz]; simpa using hr.ne')).sub
      (phase_regular z _ (by rw [hz]; simpa using hr.ne'))
  simp only [h,ite_false]
  exact analyticAt_const

lemma residue_real (b m a s : ℕ) (u : ℝ) : (residue b m a s u).im = 0 := by
  unfold residue
  split
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => phase_real (distance_pos _ _ _) _
  rfl

def offset (b m a s : ℕ) (u t : ℝ) :=
  Complex.I * residue b m a s ((u:ℂ)-t)

lemma offset_smooth (b m a s : ℕ) (u : ℝ) : ContDiff ℝ ∞ (offset b m a s u) := by
  apply ContDiff.mul contDiff_const
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h : AnalyticAt ℝ (fun t : ℝ => (u:ℂ)-(t:ℂ)) x :=
    analyticAt_const.sub (Complex.ofRealCLM.analyticAt _)
  exact (((residue_analytic b m a s ((u:ℂ)-x) (by simp)).restrictScalars (𝕜:=ℝ)).comp
    (f:=fun t : ℝ => (u:ℂ)-(t:ℂ)) h).contDiffAt

lemma source_expression (site : RowIndex k) (T : AtomTable) (N : ℕ → ℂ → ℂ)
    (i : RowIndex k) (z : ℂ) :
    siteSource site T N i z = fromMeans k (tableMeans T) i z +
      residue (site.1.val+1) (site.2+1) i.1.val i.2 z := by
  simp only [siteSource,Fusion.shifted_eq,residue,Nat.add_right_cancel_iff]

end Slots
end Kpz.ThermalDefect
