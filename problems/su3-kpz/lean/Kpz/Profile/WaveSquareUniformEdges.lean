import Kpz.Profile.WaveSquareShort
import Kpz.Profile.WaveSquareWindowed

/-!
# Uniform moments on a common spectral disk

Pulling the edge laws back to time one permits a single dominating
random variable. This works for arbitrary couplings of the edges.
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table

variable {n : ℕ} {L R : ℝ}

lemma stretch_window (B : Edge n) {t : ℝ} (ht : t ≤ L) (R : ℝ) :
    Table.size R (stretch (Real.sqrt t) B) ≤
      Table.size (Real.sqrt L*(|R|+5)) B := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (ContinuousMap.norm_le_of_nonempty _).mpr fun z => ?_
  let w := (Real.sqrt t : ℂ) * z.val
  have hw : w ∈ Metric.closedBall (0:ℂ) (|Real.sqrt L*(|R|+5)|+5) := by
    have hz : ‖z.val‖ ≤ |R|+5 := mem_closedBall_zero_iff.mp z.property
    rw [mem_closedBall_zero_iff,show w = (Real.sqrt t : ℂ) * z.val from rfl,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul (Real.sqrt_le_sqrt ht) hz (norm_nonneg _) (Real.sqrt_nonneg _)).trans
      (by linarith only [le_abs_self (Real.sqrt L*(|R|+5))])
  exact (restrictEdge (Real.sqrt L*(|R|+5)) i j B).norm_coe_le_norm ⟨w,hw⟩

theorem uniform_edges (n : ℕ) [NeZero n] {I : Type*} {L : ℝ} (_hL : 1 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] (μ : I → Measure Ω)
    (E : I → Ω → Edge n)
    (he : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧ MeasurePreserving (E i) (μ i) (axisLaw n t)) :
    Windowed μ (fun i p => Table.size (500*L) (E i p)) := by
  choose t ht hl hE using he
  have hp (i : I) : MeasurePreserving (stretch (Real.sqrt (t i)))
      (axisLaw n 1) (axisLaw n (t i)) := by
    simpa only [Real.sq_sqrt (ht i)] using axis_scale n (Real.sqrt (t i))
  have hh : Windowed (fun i => axisLaw n (t i)) (fun _ => Table.size (500*L)) := by
    refine Windowed.push ?_ hp (fun _ => (size_continuous _).aestronglyMeasurable)
    have hs := Windowed.fixed (I:=I) (axis_size n zero_le_one (Real.sqrt L*(|500*L|+5)))
    apply hs.mono (fun _ => ((size_continuous _).comp (stretch_const _)).aestronglyMeasurable)
    exact fun i => .of_forall fun B => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Table.size_pos _ _),Real.norm_eq_abs]
      exact (stretch_window B (hl i) _).trans (le_abs_self _)
  exact hh.pull (a:=id) hE

theorem rail_norm (n : ℕ) [NeZero n] {X : Edge n} (hx : Ready X) (e : Bool)
    {L : ℝ} (hl : 1 ≤ L) {z : ℂ} (hz : ‖z‖ ≤ 400*L) :
    extreme (rail e X z) ≤ (n:ℝ)^2 * Table.size (500*L) X := by
  have he : ‖1+z‖ ≤ |500*L|+5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [hl,hz,le_abs_self (500*L)]
  have hu : ‖-1-z‖ ≤ |500*L|+5 := by
    rwa [show -1-z = -(1+z) by ring,norm_neg]
  have hv (w : ℂ) (hw : ‖w‖ ≤ |500*L|+5) :
      ‖value X w‖ ≤ n^2*Table.size (500*L) X :=
    operator_bound (fun i j => entry_size _ _ i j hw)
  have hb (w : ℂ) (hw : ‖w‖ ≤ |500*L|+5) :
      ‖(value X (conj w))ᴴ‖ ≤ n^2*Table.size (500*L) X := by
    apply operator_bound
    intro i j
    rw [Matrix.conjTranspose_apply,norm_star]
    exact entry_size _ _ j i (by rwa [Complex.norm_conj])
  unfold extreme rail
  cases e
  · simp only [Bool.false_eq_true,ite_false,Matrix.inv_eq_left_inv (hx.special.reflect (-1-z))]
    exact max_le (hv _ hu) (hb _ hu)
  · simp only [ite_true,Matrix.inv_eq_right_inv (hx.special.reflect (1+z))]
    exact max_le (hb _ he) (hv _ he)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
