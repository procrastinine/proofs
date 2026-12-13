import Kpz.Profile.ScatterGaugeTimeSamples

/-!
# Diffuseness of a moving rapidity

At a fixed time, the inverse shear maps a horizontal null slice to a
null set by differentiability on the upper half-plane. Neither a lower
bound on the width of the slice nor an estimate of the Jacobian is needed.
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

lemma slice_null (s u : ℝ) : ∀ᵐ p ∂volume.restrict upper, (move s p).2 ≠ u := by
  let H := upper ∩ ((univ : Set ℝ) ×ˢ {u})
  have hh : volume H = 0 := by
    apply measure_mono_null inter_subset_right
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]
  have hd : DifferentiableOn ℝ (move (-s)) H :=
    fun p hp => (derivative (-s) hp.1).differentiableAt.differentiableWithinAt
  rw [ae_iff, Measure.restrict_apply' measurable_upper]
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hh)
  rintro p ⟨hp,h⟩
  exact ⟨_,⟨move_mem s h,mem_univ _,not_not.mp hp⟩,undo s h⟩

def rapidityAt (e : Fin m → ℝ) (s : ℝ) (x : Point d m) : ℝ :=
  e x.1.1 * (move (s*e x.1.1) x.2).2

lemma rapidityAt_measurable (d : ℕ) (e : Fin m → ℝ) (s : ℝ) : Measurable (rapidityAt (d:=d) e s) :=
  measurable_from_prod_countable_right fun j =>
    (measurable_const (a := e j.1)).mul (move_measurable (s*e j.1)).snd

lemma rapidityAt_diffuse (C : Cutoff) (d : ℕ) [NeZero d] (f : Family e η) (s u : ℝ) :
    ∀ᵐ x ∂(timeLaw C d f : Measure (Point d m)), rapidityAt e s x ≠ u := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h := (measurableSet_eq_fun (rapidityAt_measurable d e s) (measurable_const (a := u))).compl
  apply (Measure.ae_prod_iff_ae_ae h).mpr
  exact .of_forall fun j => (slice_null (s*e j.1) (u/e j.1)).mono fun p hp he =>
    hp ((eq_div_iff (f.pos j.1).ne').mpr (by rw [mul_comm];exact he))

def reliable (C : Cutoff) (d : ℕ) (e : Fin m → ℝ) :=
  {x : Point d m | source C d (e x.1.1) x.2 ≠ 0}

lemma reliable_measurable (C : Cutoff) (d : ℕ) [NeZero d] (e : Fin m → ℝ) :
    MeasurableSet (reliable C d e) :=
  (measurableSet_eq_fun (show Measurable (fun x : Point d m => source C d (e x.1.1) x.2)
    from measurable_from_prod_countable_right fun j => source_measurable C d (e j.1))
      measurable_const).compl

lemma ae_reliable (C : Cutoff) (d : ℕ) [NeZero d] (f : Family e η) :
    ∀ᵐ x ∂(timeLaw C d f : Measure (Point d m)), x ∈ reliable C d e := by
  apply (ae_withDensity_iff (intensity_measurable C d e).ennreal_ofReal).mpr
  exact .of_forall fun x hx h => hx (by simp [intensity,h])

end Kpz.Profile.Gauge.Shear
