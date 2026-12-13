import Kpz.Profile.ScatterGaugeSpectral

/-!
# A single exceptional set for all coefficient choices

For a fixed list of marks, the conditional variance is continuous in
the weights. A countable dense set therefore suffices when each weight
is to be chosen as a function of the observed momentum.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

def allowance (t : ℝ) (a : Mark d) :=
  ‖(markVariance a:ℂ)⁻¹‖ * (‖momentumFactor (markDenom a) (Abel.phase t)‖ * 2) + Dk t

lemma deviation_bound (p : ℝ × Ω) (a : Mark d) :
    ‖deviation J a p‖ ≤ allowance p.1 a := by
  have hr : ‖1-J.F p a.1 a.2‖ ≤ 2 := by
    simpa only [norm_one,J.unit,one_add_one_eq_two] using norm_sub_le (1:ℂ) (J.F p a.1 a.2)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Abel.phase_gap]
  unfold allowance
  gcongr

set_option maxHeartbeats 800000 in
lemma deviation_measurable (t : ℝ) (a : Mark d) :
    Measurable (fun z => deviation J a (t,z)) := by
  have hp : Measurable (fun z => J.F (t,z) a.1 a.2) :=
    (J.measurable.comp (measurable_prodMk_right (y := a))).comp (measurable_prodMk_left (x := t))
  unfold deviation
  dsimp only
  exact (measurable_const.mul (measurable_const.mul (measurable_const.sub hp))).sub
    measurable_const

lemma total_upper (h : Scales x c D B ρ) (p : ℝ × Ω) :
    ‖‖totalDeviation J x c p‖^2‖ ≤ (∑ i, ∑ j, B * allowance p.1 (x i j))^2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hl := (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => |c i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (h.variation i)
  exact mul_le_mul hl (deviation_bound J _ _) (norm_nonneg _) h.mass

lemma total_measurable (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (t : ℝ) :
    Measurable (fun z => ‖totalDeviation J x c (t,z)‖^2) := by
  have hm (a : Mark d) := deviation_measurable J t a
  unfold totalDeviation
  fun_prop

variable [IsMarkovKernel κ]

lemma total_integrable (h : Scales x c D B ρ) (t : ℝ) :
    Integrable (fun z => ‖totalDeviation J x c (t,z)‖^2) (κ t) :=
  Integrable.of_bound (total_measurable J x c t).aestronglyMeasurable
    ((∑ i, ∑ j, B * allowance t (x i j))^2) (.of_forall fun z => h.total_upper J (t,z))

set_option maxHeartbeats 800000 in
lemma variance_continuous (x : Fin m → α → Mark d) (D B ρ t : ℝ) :
    Continuous (fun a : {a | Scales x a D B ρ} =>
      ∫ z, ‖totalDeviation J x a.1 (t,z)‖^2 ∂κ t) := by
  apply continuous_of_dominated (bound := fun _ => (∑ i, ∑ j, B * allowance t (x i j))^2)
  · intro a
    exact (total_measurable J x a.1 t).aestronglyMeasurable
  · intro a
    exact .of_forall (fun z => total_upper J a.2 (t,z))
  · exact integrable_const _
  filter_upwards with z
  unfold totalDeviation
  refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const)) _
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val))

open TopologicalSpace

theorem simultaneous (h : Scales x c D B ρ) (k : Fin n)
    (A : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    ∀ᵐ p ∂brillouin, ∀ a : Fin m → α → ℝ, Scales x a D B ρ →
      (∫ z, ‖totalDeviation A x a (p,z)‖^2 ∂κ p) ≤
        4*π*(m*B^2*(D+6*m*ρ)*n)*Dk p^2 := by
  let C := {a | Scales x a D B ρ}
  let : Nonempty C := ⟨⟨c,h⟩⟩
  have he (i : ℕ) := spectral (show Scales x (denseSeq C i).1 D B ρ from (denseSeq C i).2) k A
  filter_upwards [ae_all_iff.mpr he] with p hp
  intro a ha
  exact (denseRange_denseSeq C).induction_on (⟨a,ha⟩ : C)
    (p := fun b => (∫ z, ‖totalDeviation A x b.1 (p,z)‖^2 ∂κ p) ≤
      4*π*(m*B^2*(D+6*m*ρ)*n)*Dk p^2)
    (isClosed_le (variance_continuous A x D B ρ p) continuous_const) hp

end Scales
end Kpz.Profile.Cut.Contact
