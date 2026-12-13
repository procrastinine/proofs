import Kpz.Profile.WaveSquareReality
import Kpz.Profile.WaveSquareFactorization

/-!
# Two evaluations of the same finite product

The global argument is small enough that the local coordinates lie
within the unchanged part of both extended curves. This gives the
factorization identity on a common open disk for all sufficiently
fine products.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ENNReal Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh

open Square Square.Disk

variable {n : ℕ} [NeZero n] {u x : ℝ} (m : Mesh n u x)

lemma translated {j : ℕ} (hj : 1/2 ≤ Rail.reach j) (p : m.Sample j) (e o : Bool)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (m.snapshot j p).read e o (localize (rapidity e) (((1/4:ℝ):ℂ)*w)) =
      rail (m.small j) (m.labels j e) (m.source j o p) w := by
  have hb : |rapidity e| ≤ 1 := by cases e <;> simp [rapidity]
  have hz : ‖((1/4:ℝ):ℂ)*w‖ ≤ 1/4 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    exact mul_le_of_le_one_right (by norm_num) hw
  have hd : 1+(rapidity e:ℂ)*(((1/4:ℝ):ℂ)*w) ≠ 0 := by
    intro he
    have hn : ‖(rapidity e:ℂ)*(((1/4:ℝ):ℂ)*w)‖ ≤ 1/4 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hz
    rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hn
    norm_num at hn
  rw [m.snapshot_read j p e o ((localize_norm hz hb).trans hj),
    Rail.translated (m.small j) _ hd]

lemma crossing {j : ℕ} (hj : 1/2 ≤ Rail.reach j) (p : m.Sample j)
    {z : ℂ} (hz : ‖z‖ ≤ 1/4) : (m.snapshot j p).Balanced z := by
  let w := (4:ℂ)*z
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = (4:ℂ)*z from rfl,norm_mul,Complex.norm_ofNat]
    linarith
  have he : ((1/4:ℝ):ℂ)*w = z := by unfold w; push_cast; ring
  have hl (o) : (m.snapshot j p).read false o z =
      rail (m.small j) (m.P j).L (m.source j o p) w := by
    simpa only [he,rapidity,localize,labels,Bool.false_eq_true,ite_false,
      Complex.ofReal_zero,zero_mul,add_zero,div_one] using m.translated hj p false o hw
  have hm (o) : (m.snapshot j p).read true o (localize 1 z) =
      rail (m.small j) (m.P j).M (m.source j o p) w := by
    simpa only [he,rapidity,labels,ite_true] using m.translated hj p true o hw
  have hc := rail_reorder (m.small j) _ p w (m.P j).rect.order (by norm_num) hw
  rw [rail_append,rail_append] at hc
  rw [Table.Balanced,Table.P,Table.Q,Table.R,Table.S,hl,hm,hl,hm]
  exact hc.symm

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Mesh
