import Kpz.Profile.WaveSquareAnchored

/-!
# The expected trace in the limit of the finite squares

The two different local variables agree with those of the rational
products on a fixed disk. Reflection converts the return path to a
continuous matrix test there, so the same limit applies to curvature.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x q : ℝ} {ν : ProbabilityMeasure (Table n)} (m : Mesh n u x)

set_option maxHeartbeats 600000 in
lemma test_eq {j : ℕ} (hj : 1/2 ≤ Rail.reach j) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    m.test j z = Anchor.expected (m.law j) z := by
  have hp : Continuous (fun A : Table n => (A,z)) := continuous_id.prodMk continuous_const
  have hc := (Anchor.joint (n := n)).comp hp
  change Continuous (fun A : Table n => Anchor.test A z) at hc
  rw [Anchor.expected,← (m.physical j).map_eq,
    integral_map (m.snapshot_measurable j).aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [m.lines_ae j] with p hp
  have hw : Anchor.left z = ((1/4:ℝ):ℂ)*(-z) := by rw [Anchor.left,clip_id one_pos hz]
  have hl : (m.snapshot j p).P (Anchor.left z) = rail (m.small j) (m.P j).L p (-z) := by
     simpa only [Table.P,hw,rapidity,localize,labels,Bool.false_eq_true,ite_false,
       Complex.ofReal_zero,zero_mul,add_zero,div_one,source,id_eq] using
       m.translated hj p false false (w := -z) (by rwa [norm_neg])
  have hr : (m.snapshot j p).R (Anchor.right z) =
      rail (m.small j) (m.P j).M ((m.P j).rect.map p) (-z) := by
    simpa only [Table.R,Anchor.right,hw,rapidity,labels,ite_true,source] using
      m.translated hj p true true (w := -z) (by rwa [norm_neg])
  have hin : ((m.snapshot j p).R (conj (Anchor.right z)))ᴴ *
      (m.snapshot j p).R (Anchor.right z) = 1 := by
     have hY := (Anchor.right_bound z).trans hj
     unfold Table.R
     rw [m.snapshot_read j p true true (by rw [Complex.norm_conj]; exact hY),
         m.snapshot_read j p true true hY]
     exact Rail.reflect ((m.fine j true).disk (show Rail.reach j ≤ _ by
       linarith [Rail.reach_pos j])) (hp true) hY
  rw [hr] at hin
  have hb := rail_inverse (m.small j) (m.P j).M ((m.P j).rect.map p) (-z) (hp true)
  have eq := (Matrix.inv_eq_left_inv hb).symm.trans (Matrix.inv_eq_left_inv hin)
  change normalized (relative (m.small j) (m.P j).L (m.P j).M
    ((m.P j).rect.map) p (-z)) = Anchor.test (m.snapshot j p) z
  rw [relative, Anchor.test,Table.ratio,hl,eq]

theorem anchor (hq : 0<q) (h : SquareLaw (Mesh.length u x) ν) :
    TendstoLocallyUniformlyOn m.test (Circle.anchor q (1/4)
      (kernelMean (ν : Measure (Table n)) (Table.loop q))) atTop (ball 0 1) := by
  have hg := Anchor.converge m.entries (m.converge h)
  rw [isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have ht := isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    hg.tendstoLocallyUniformlyOn z hz
  refine ht.congr' ?_
  filter_upwards [tendsto_fst.eventually (Rail.reach_large (1/2)),
    tendsto_snd.eventually (isOpen_ball.mem_nhds hz)] with a ha hb
  rw [m.test_eq ha.le (mem_ball_zero_iff.mp hb).le,
    Anchor.read hq h.factored (mem_ball_zero_iff.mp hb).le]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh
