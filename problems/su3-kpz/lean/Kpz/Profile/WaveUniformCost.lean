import Kpz.Profile.WaveUniformRotation
import Kpz.Profile.ScatterLong

/-!
# Exact cost of a discrete rectangle

The two possible paths between the opposite corners have the same
total charge. The classical cost can therefore be evaluated on the
two adjacent corners used to define the covariance, including the
factor of two in the squared difference.
-/

noncomputable section

open MeasureTheory Matrix Filter Set Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {ι : Type} {s : ι → RowLabel} {L M : List ι}

lemma current_charge {Q : SquareMatrix n} (hz : trace Q = 0)
    (s : ι → RowLabel) (L : List ι) (p : ι → Plane (Fin n)) :
    scalar Q (current s L p) = charge s Q L p := by
  induction L with
  | nil => simp [current,scalar,charge]
  | cons i L ih =>
    change scalar Q (spin s p i + current s L p) =
      (s i).r * (trace (Q * (p i).val)).re + charge s Q L p
    rw [scalar_add,ih,scalar,spin,Matrix.mul_smul,trace_smul,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,hz]
    simp

variable [Fintype ι]

lemma radius_exists (s : ι → RowLabel) : ∃ R : ℝ, 0 < R ∧ ∀ i, Small R (s i) := by
  have hs : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ i, Small R (s i) := by
    refine eventually_all.mpr (fun i => ?_)
    have hv : Continuous (fun R => |(s i).v * R|) := by fun_prop
    have hr : Continuous (fun R => (s i).r * |R|) := by fun_prop
    filter_upwards [hv.continuousWithinAt.eventually
      (gt_mem_nhds (show |(s i).v * 0| < (1:ℝ)/2 by simp)),
      hr.continuousWithinAt.eventually
        (gt_mem_nhds (show (s i).r * |0| < (1:ℝ)/2 by simp))] with R hv hr
    exact ⟨hv.le,hr.le⟩
  exact (eventually_mem_nhdsWithin.and hs).exists

variable [NeZero n] (D : Rectangle n s L M)

lemma Rectangle.difference_charge {Q : SquareMatrix n} (hz : trace Q = 0) :
    ∀ᵐ p ∂ArrayLaw n ι, scalar Q (difference s L M D.map p) =
      charge s Q L (D.map p) - charge s Q M p := by
  obtain ⟨R,hr,hR⟩ := radius_exists s
  filter_upwards [D.two_paths hR hr] with p hp
  rw [hp.1,← current_charge hz,← current_charge hz]
  simp [scalar,Matrix.mul_sub]

theorem Rectangle.cost (hn : 1 < n) (hs : Separated s (L ++ M))
    {Q : SquareMatrix n} (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n) :
    2 * classicalCost (fun _ => lineLaw n) s Q L M D.map =
      duration n s L + duration n s M - 2 * D.covariance := by
  rw [classicalCost,mul_div_cancel₀ _ (two_ne_zero' ℝ),← D.one_probe hn hs hq hz hm]
  refine integral_congr_ae ?_
  filter_upwards [D.difference_charge hz] with p hp
  rw [hp]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
