import Kpz.Profile.WaveSquareWindowBounds
import Kpz.Profile.WaveSquareUnitEdge

/-!
# Uniform integrability for bounded side lengths

Rescaling the spectral argument allows all edge norms to be tested
against a fixed unit-duration law. Independence of different sides
is unnecessary for the resulting moment estimates.
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Schur Square.Circle Square.Disk Square.Disk.Table

variable {n : ℕ} {I : Type*} {R : ℝ}

lemma stretch_size (B : Edge n) {t : ℝ} (ht' : t ≤ R) :
    Table.size 0 (stretch (Real.sqrt t) B) ≤ (n:ℝ)^2 * Table.size (5*Real.sqrt R) B := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, Table.size (5*Real.sqrt R) B := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (ContinuousMap.norm_le_of_nonempty _).mpr fun z => ?_
      apply entry_size (5*Real.sqrt R) B i j (z:=(Real.sqrt t:ℂ)*z.val)
      have hz : ‖z.val‖ ≤ 5 := by
        simpa only [Metric.mem_closedBall,dist_zero_right,abs_zero,zero_add] using z.property
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt R * 5 := mul_le_mul (Real.sqrt_le_sqrt ht') hz (norm_nonneg _)
          (Real.sqrt_nonneg _)
        _ ≤ _ := by linarith [le_abs_self (5 * Real.sqrt R)]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

variable (n : ℕ) [NeZero n] {t : I → ℝ}

lemma axis_window (h : ∀ i, 0 ≤ t i) (hb : ∀ i, t i ≤ R) :
    Windowed (fun i => axisLaw n (t i)) (fun _ => Table.size 0) := by
  have hp (i : I) : MeasurePreserving (stretch (Real.sqrt (t i)))
      (axisLaw n 1) (axisLaw n (t i)) := by
    simpa only [Real.sq_sqrt (h i)] using axis_scale n (Real.sqrt (t i))
  refine Windowed.push ?_ hp (fun i => (size_continuous _).aestronglyMeasurable)
  have hs := Windowed.fixed (I:=I) (axis_size n zero_le_one (5*Real.sqrt R))
  apply ((Windowed.constant _ ((n:ℝ)^2)).mul hs).mono
  · exact fun i => ((size_continuous 0).comp (stretch_const _)).aestronglyMeasurable
  exact fun i => .of_forall fun B => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Table.size_pos _ _),Real.norm_eq_abs]
    exact (stretch_size B (hb i)).trans (le_abs_self _)

namespace Physical

variable {T : I → Bool → ℝ}

lemma guard_window (h : ∀ i e, 0 ≤ T i e) (hb : ∀ i e, T i e ≤ R) (e : Bool) :
    Windowed (fun i => timed n (T i)) (fun _ => Circle.guard e) := by
  have hs := axis_window n (t:=fun i => T i e) (fun i => h i e) (fun i => hb i e)
  exact (Windowed.constant _ ((n:ℝ)^2)).mul
    (hs.pull (a:=id) (b:=fun _ => Table.edge e e)
      (fun i => (actual n (h i)).marginal (h i) e e))

lemma budget_window (h : ∀ i e, 0 ≤ T i e) (hb : ∀ i e, T i e ≤ R) :
    Windowed (fun i => timed n (T i)) (fun _ => budget) :=
  (guard_window n h hb true).mul (guard_window n h hb false)

lemma rotor_window (h : ∀ i e, 0 ≤ T i e) (hb : ∀ i e, T i e ≤ R) (K₀ : Op Space) :
    Windowed (fun i => timed n (T i)) (fun _ => rotor K₀) := by
  have hg := budget_window n h hb
  apply ((hg.mul (.constant _ ‖Cauchy.block n (hardy K₀)‖)).mul hg).mono
  · exact fun i => (rotor_moments ((actual n (h i)).local_bound (h i)) (actual n (h i)).factored
      K₀).measurable
  intro i
  filter_upwards [(actual n (h i)).factored] with A hA
  rw [Real.norm_eq_abs]
  exact (rotor_guard hA K₀).trans (le_abs_self _)

theorem kernel_window (R : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) R, ∀ p ∈ Circle.band, ‖kernel n t p‖ ≤ C := by
  have hg := budget_window n (T:=fun i : Icc (0:ℝ) R => fun _ => i.val)
    (fun i _ => i.property.1) (fun i _ => i.property.2)
  obtain ⟨C,hC⟩ := hg.bound 2
  refine ⟨C,fun t ht p hp => ?_⟩
  let i : Icc (0:ℝ) R := ⟨t,ht⟩
  have he : kernel n t p = (∫ A, Table.observation 1 p A ∂(law n t : Measure (Table n))) := by
    apply integral_congr_ae
    filter_upwards [(square n ht.1).factored] with A hA
    rw [Table.observation,← hA.back]
  rw [he]
  refine (norm_integral_le_of_norm_le ((hg.moments i).powers 2) ?_).trans (hC i)
  exact .of_forall fun A => by
    rw [Real.norm_eq_abs,abs_of_nonneg (budget_pos _),sq]
    exact observation_guard A hp

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
