import Kpz.Headline.TraceRows
import Kpz.Profile.LimitMarked

/-!
# Sampling the physical row spectrum with the classical Poisson law

The same list law can be used at every scale. A uniform second-moment
estimate for its length permits passing from fixed products to their
expectation without choosing scale-dependent lists.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {C : Cutoff} {B e N T : ℝ}

lemma classical_marks (J : JointRows hS q Q κ) (w : Window C d B e N) (x t : ℝ) :
    let A := under (classicalRate C d e x t)
    Marks hS J.spectrum markHeight (label w.positive) N A (forward d) (retained (rows J N) A) := by
  intro A
  refine ⟨fun p => (height_lt _).le,fun p => height_pos _,measurable_forward d,?_,?_,?_⟩
  · intro p _
    have hr := slab_bounds w.positive w.small (label_in_slab w.positive p)
    exact (Nat.floor_le (mul_nonneg w.scale.le hr.1.le)).trans
      (mul_le_of_le_one_right w.scale.le hr.2)
  · intro p hp
    have hc := classical_label w.positive hp
    have hw : 1 ≤ width N (label w.positive p) := by
      apply Nat.le_floor
      rw [Nat.cast_one,hc.2.1]
      linarith only [mul_le_mul_of_nonneg_right hc.1.1 w.scale.le,w.wide]
    have hm : markMultiplier (forward d) (retained (rows J N) A) p =
        fun z => rows J N z p.1.1.1 ((label w.positive p).r,(label w.positive p).v) := by
      funext z
      rw [markMultiplier,retained,retainedFactor_eq _ hp,hc.2.1]
      have hz : p ∈ forward d ↔ p.1.1.2 = true := Iff.rfl
      simp only [oriented,hz,Function.comp_apply,show (label w.positive p).v = p.1.2.2 from rfl]
      cases p.1.1.2 <;> simp
    rw [hm]
    let I : RowIndex d := (p.1.1.1,width N (label w.positive p)-1)
    let T (s : ℕ) := ((exteriorRectangle (height_lt p.1.1.1).le s).realGate S hS
      (height_lt p.1.1.1).le (height_pos p.1.1.1) (N*(label w.positive p).v)).Trow
    have hi : T (width N (label w.positive p)) =
        rectangularRows S hS I (N*(label w.positive p).v) := by
      change T _ = T (width N (label w.positive p)-1+1)
      rw [Nat.sub_add_cancel hw]
    change Diagonal J.spectrum (T _) _
    rw [hi]
    exact J.diagonal I _
  intro p hp
  exact .of_forall fun z => retainedFactor_omit _ hp

lemma sample_limit (J : JointRows hS q Q κ) (w : Window C d B e T) (x t : ℝ)
    (s : Sample (Mark d)) (hs : Function.Injective (sampleMarks rapidity s)) :
    let A := under (classicalRate C d e x t)
    Tendsto (fun N => quantumCost N κ (retained (rows J N) A) s) atTop
      (𝓝 (classicalSample A (forward d) markHeight (label w.positive) Q s)) := by
  intro A
  let L := positiveList A (forward d) s
  let M := negativeList A (forward d) s
  let r := sampleMarks (label w.positive) s
  let a := sampleMarks (fun z => z.1.1.1) s
  have hn : (L++M).Nodup := signedLists_nodup A (forward d) s
  have hw (i : Fin s.1) : (r i).r ≤ 1 :=
    (slab_bounds w.positive w.small (label_in_slab w.positive _)).2
  have ha : classicalSample A (forward d) markHeight (label w.positive) Q s =
      2*planeCost (height ∘ a) Q L M r/2 := by
    unfold classicalSample
    have hh : sampleMarks markHeight s = height ∘ a := by funext; rfl
    rw [hh,mul_div_cancel_left₀ _ (by norm_num)]
  rw [ha]
  refine ((rows_limit J a hn hs hw).div_const 2).congr' (.of_forall fun N => ?_)
  dsimp only
  rw [quantumCost,← integral_div,← integral_div]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [scaled,productCost,retained_distance w.positive]
  change distance (rows J N) a r L M z / _ / _ / _ = distance (rows J N) a r L M z / _ / _ / _
  ring

variable [IsMarkovKernel κ]

lemma classical_bound (J : JointRows hS q Q κ) (w : Window C d B e N) (x t : ℝ) :
    RowBound N ((d:ℝ)/4) κ (retained (rows J N) (under (classicalRate C d e x t))) := by
  have hn : 1 ≤ N := by nlinarith only [w.wide,w.scale,w.small]
  exact (classical_marks J w x t).rowBound J.hermitian J.traceless hn le_rfl
    (retained_measurable (rows_measurable J N)
      (under_measurable (w.classical_density x t).measurable)) (retained_unit (rows_unit J N) _)

theorem mean_limit [NeZero (d-1)] (J : JointRows hS q Q κ) (w : Window C d B e T) (x t : ℝ) :
    let A := under (classicalRate C d e x t)
    let ρ := law d w.bounds.one e x t
    Tendsto (fun N => ∫ s, quantumCost N κ (retained (rows J N) A) s
      ∂sampleLaw ρ.mass ρ.normalize) atTop (𝓝 (Cell.profile Q C w.bounds.one e x t)) := by
  intro A ρ
  have he : ∀ᶠ N : ℝ in atTop, Window C d B e N := by
    filter_upwards [eventually_ge_atTop (4/e),eventually_gt_atTop 0] with N hN hn
    exact ⟨w.bounds,w.dimension,w.positive,w.small,hn,(div_le_iff₀' w.positive).mp hN⟩
  rw [Cell.profile,dite_eq_left w.positive]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ((d:ℝ)/4)*(1+(s.1:ℝ))^2) ?_ ?_
    ((sample_moment (sample_length ρ.mass (ρ.normalize : Measure (Mark d))) 2).1.const_mul _) ?_
  · filter_upwards [he] with N hN
    exact ((classical_bound J hN x t).quantum_integrable ρ.mass ρ.normalize).aestronglyMeasurable
  · filter_upwards [he] with N hN
    refine .of_forall fun s => ?_
    rw [Real.norm_eq_abs]
    exact (classical_bound J hN x t).cost_le hN.scale (by have := w.dimension; positivity) s
  filter_upwards [w.distinct_rapidities x t] with s hs
  exact sample_limit J w x t s hs

end Kpz.Headline.Static
