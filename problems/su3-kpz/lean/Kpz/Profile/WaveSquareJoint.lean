module

public import Kpz.Profile.WaveSquareChange

/-!
# A measurable split basis for independent Haar flags

For each block partition and every pair of independent uniform
orthonormal bases the split coordinates satisfy both endpoint estimates.
Only the distribution of the relative rotation is needed, so the
two bases may also be correlated when this distribution stays uniform.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

open Square.Rotation

variable {n t : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem joint_of_relative (P : Groups n t) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → RotationGroup n) (hu : Measurable U) (hv : Measurable V)
    (hr : μ.map (fun ω => (U ω)⁻¹ * V ω) = haar n) :
    ∃ X : Factor μ n, Frame X t ∧ ∀ᵐ ω ∂μ, P.Normal (U ω).val (V ω).val (X.value ω) := by
  let G := fun ω => (U ω)⁻¹ * V ω
  let A := fun ω => (U ω).val * P.relativeBasis (G ω)
  have hg : Measurable G := hu.inv.mul hv
  have h₁ : Coefficients (fun ω => (U ω).val) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => (measurable_entry i j).comp hu
  have h₂ : Coefficients (fun ω => P.relativeBasis (G ω)) := P.relativeBasis_entries.comp hg
  have hn : ∀ᵐ ω ∂μ, P.Normal (U ω).val (V ω).val (A ω) := by
    have hh := P.lower_relative
    rw [← hr] at hh
    filter_upwards [ae_of_ae_map hg.aemeasurable hh] with ω hω
    exact P.normal_relative _ _ hω
  let X : Factor μ n := ⟨A,(h₁.mul h₂).entry,hn.mono fun _ h => h.invertible⟩
  exact ⟨X,frame_of_normal hu hv hr hn,hn⟩

theorem joint (P : Groups n t) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → RotationGroup n) (hu : Measurable U) (hv : Measurable V)
    (hi : IndepFun U V μ) (hU : μ.map U = haar n) (hV : μ.map V = haar n) :
    ∃ X : Factor μ n, Frame X t ∧ ∀ᵐ ω ∂μ, P.Normal (U ω).val (V ω).val (X.value ω) :=
  P.joint_of_relative μ U V hu hv (relative_haar hu hv hi hU hV)

end Kpz.Profile.UniformColour.Certificate.Angular.Groups
