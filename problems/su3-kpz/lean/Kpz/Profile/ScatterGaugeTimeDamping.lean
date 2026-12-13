import Kpz.Profile.ScatterGaugeTimeCap

/-!
# Conditional damping in the actual Poisson representation

The upper bound on the loss holds for every fixed mark outside its
own exceptional set of momenta. Passing to the corresponding mark
distribution first gives the simultaneous estimate needed for
integration against the temporal intensity.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {F : ℝ × Ω → X → ℂ} {l : X → Contact.Mark d}

lemma loss_integrable (J : JointRows hS q Q κ) (k : ℝ) (b : Contact.Mark d) :
    Integrable (fun z => J.loss (k,z) b) (κ k) :=
  Integrable.of_bound ((J.measurable_loss_at k).comp
    (measurable_prodMk_right (y := b))).aestronglyMeasurable 2
    (.of_forall fun z => by rw [Real.norm_eq_abs];exact J.loss_bound _ _)

lemma conditional_mean (J : JointRows hS q Q κ) (r : ℝ≥0)
    (hF : Measurable (Function.uncurry F)) (hu : ∀ w x, ‖F w x‖ = 1)
    (hl : ∀ w x, 1-(F w x).re = J.loss w (l x)) (w : ℝ × Ω) :
    poissonLoss r ν (F w) = (r:ℝ)*(∫ x, J.loss w (l x) ∂ν) := by
  have hm : Measurable (F w) := hF.comp measurable_prodMk_left
  have hi : Integrable (F w) ν := (integrable_const (1:ℝ)).mono'
    hm.aestronglyMeasurable (.of_forall fun x => (hu w x).le)
  have hr : (∫ x, (F w x).re ∂ν) = (∫ x, F w x ∂ν).re := integral_re hi
  simp_rw [←hl]
  have ht : Integrable (fun x => (F w x).re) ν := hi.re
  rw [integral_sub (integrable_const _) ht,hr,integral_const,probReal_univ,one_smul]
  rfl

theorem conditional_loss (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (r : ℝ≥0)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hF : Measurable (Function.uncurry F)) (hu : ∀ w x, ‖F w x‖ = 1)
    (hl : ∀ w x, 1-(F w x).re = J.loss w (l x)) (hm : Measurable l) :
    ∀ᵐ k ∂brillouin,
      Integrable (fun z => poissonLoss r ν (F (k,z))) (κ k) ∧
      (∫ z, poissonLoss r ν (F (k,z)) ∂κ k) ≤
        (r:ℝ)*(∫ x, cap k (l x) ∂ν) := by
  filter_upwards [J.simultaneous hh ht hq (ν.map l)] with k hk
  let G := fun z x => J.loss (k,z) (l x)
  have hG : Measurable (Function.uncurry G) :=
    (J.measurable_loss_at k).comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have hcap : Integrable (fun x => cap k (l x)) ν :=
    Integrable.of_bound ((cap_measurable d k).comp hm).aestronglyMeasurable 2
      (.of_forall fun x => by rw [Real.norm_eq_abs];exact cap_two _ _)
  have he : ∀ᵐ x ∂ν, Integrable (fun z => G z x) (κ k) ∧
      (∫ z, G z x ∂κ k) ≤ cap k (l x) := by
    filter_upwards [ae_of_ae_map hm.aemeasurable hk] with x hx
    have hhi := loss_integrable J k (l x)
    refine ⟨hhi,le_min ?_ hx.1⟩
    exact (integral_mono hhi (integrable_const (2:ℝ)) fun z =>
      (le_abs_self _).trans (J.loss_bound _ _)).trans_eq (by simp)
  obtain ⟨_,hi,hb⟩ := Angle.integral_bound_prod hG (fun _ _ => J.loss_nonneg _ _) he hcap
  simp_rw [conditional_mean J r hF hu hl]
  rw [integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left hb (by positivity)⟩

variable [NeZero (d-1)] [NeZero m]

theorem time_damping (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (h : MomentBudget C d B) (f : Family e η)
    (hs : |s| ≤ 1) (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    let ρ := timeLaw C d f
    let V := fun w => poissonLoss ρ.mass (ρ.normalize:Measure (Point d m))
      (oneFactor J C e N s w)
    ∀ᵐ k ∂brillouin, Integrable (fun z => V (k,z)) (κ k) ∧
      (∫ z, V (k,z) ∂κ k) ≤ lossRate d B η*N^4*Dk k^2 := by
  intro ρ V
  have hk := conditional_loss J hh ht hq ρ.mass (ρ.normalize:Measure (Point d m))
    (factor_measurable J C e N s) (factor_unit J C e N s) (factor_loss J C e N s)
    (selected_measurable d e N s)
  exact hk.mono fun k h₁ => ⟨h₁.1,h₁.2.trans (cap_mean h f hs hM k)⟩

end Kpz.Profile.Gauge.Shear
