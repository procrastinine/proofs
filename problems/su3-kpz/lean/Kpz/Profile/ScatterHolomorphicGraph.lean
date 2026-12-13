import Kpz.Profile.ScatterPairStrip

/-!
# Holomorphic dependence from a moving basis

Suppose that vectors and their images under a matrix admit local
holomorphic lifts. At a fixed parameter these vectors form a subspace.
If the subspace is full, lifting a basis expresses the matrix locally
as a product with an invertible holomorphic denominator.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : ℂ → Matrix ι ι ℂ} {t : ℂ}

def liftedVectors (V : ℂ → Matrix ι ι ℂ) (t : ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∃ f g : ℂ → ι → ℂ, DifferentiableAt ℂ f t ∧ DifferentiableAt ℂ g t ∧
    f t = v ∧ ∀ᶠ z in 𝓝 t, V z *ᵥ f z = g z}
  zero_mem' := ⟨fun _ => 0, fun _ => 0, differentiableAt_const _, differentiableAt_const _, rfl,
    Eventually.of_forall fun _ => mulVec_zero _⟩
  add_mem' := by
    rintro v w ⟨f, g, hf, hg, rfl, hv⟩ ⟨f', g', hf', hg', rfl, hw⟩
    refine ⟨f + f', g + g', hf.add hf', hg.add hg', rfl, ?_⟩
    filter_upwards [hv, hw] with z hz hz'
    rw [Pi.add_apply, Pi.add_apply, mulVec_add, hz, hz']
  smul_mem' := by
    rintro c v ⟨f, g, hf, hg, rfl, hv⟩
    refine ⟨c • f, c • g, hf.const_smul c, hg.const_smul c, rfl, ?_⟩
    filter_upwards [hv] with z hz
    rw [Pi.smul_apply, Pi.smul_apply, mulVec_smul, hz]

lemma differentiable_action (A : Matrix ι ι ℂ) {f : ℂ → ι → ℂ} (hf : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun z => A *ᵥ f z) t :=
  (A.mulVecLin.toContinuousLinearMap.differentiableAt).comp t hf

lemma lifted_affine {A B C D : Matrix ι ι ℂ}
    (h : ∀ᶠ z in 𝓝 t, V z * (A + z • B) = (C + z • D) * V z)
    {v : ι → ℂ} (hv : v ∈ liftedVectors V t) :
    (A + t • B) *ᵥ v ∈ liftedVectors V t := by
  obtain ⟨f, g, hf, hg, rfl, he⟩ := hv
  refine ⟨fun z => (A + z • B) *ᵥ f z, fun z => (C + z • D) *ᵥ g z, ?_, ?_, rfl, ?_⟩
  · simp only [add_mulVec, smul_mulVec]
    exact (differentiable_action A hf).add (differentiableAt_id.smul (differentiable_action B hf))
  · simp only [add_mulVec, smul_mulVec]
    exact (differentiable_action C hg).add (differentiableAt_id.smul (differentiable_action D hg))
  filter_upwards [he, h] with z hz hz'
  rw [mulVec_mulVec, hz', ← mulVec_mulVec, hz]

lemma lifted_constant {A : Matrix ι ι ℂ}
    (h : ∀ᶠ z in 𝓝 t, V z * A = A * V z)
    {v : ι → ℂ} (hv : v ∈ liftedVectors V t) :
    A *ᵥ v ∈ liftedVectors V t := by
  have h' : ∀ᶠ z in 𝓝 t, V z * (A + z • 0) = (A + z • 0) * V z := by simpa using h
  simpa using lifted_affine h' hv

def columns (f : ι → ℂ → ι → ℂ) (t : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => f j t i

lemma differentiable_columns {f : ι → ℂ → ι → ℂ}
    (hf : ∀ j, DifferentiableAt ℂ (f j) t) : DifferentiableAt ℂ (columns f) t := by
  let L : (ι → ι → ℂ) →L[ℂ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have hu : DifferentiableAt ℂ (fun z i j => f j z i) t :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      differentiableAt_pi.mp (hf j) i
  exact L.differentiableAt.comp t hu

theorem differentiable_of_lifts (h : ∀ v, v ∈ liftedVectors V t) : DifferentiableAt ℂ V t := by
  have hb (j : ι) : ∃ f g : ℂ → ι → ℂ, DifferentiableAt ℂ f t ∧ DifferentiableAt ℂ g t ∧
      f t = Pi.single j 1 ∧ ∀ᶠ z in 𝓝 t, V z *ᵥ f z = g z := h _
  choose f g hf hg hv he using hb
  have hF := differentiable_columns hf
  have hG := differentiable_columns hg
  have hu : IsUnit (columns f t) := by
    suffices columns f t = 1 by rw [this]; exact isUnit_one
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [mulVec_single_one, one_mulVec]
    exact hv j
  have hi : ∀ᶠ z in 𝓝 t, IsUnit (columns f z) :=
    hF.continuousAt (Units.isOpen.mem_nhds hu)
  apply (hG.mul (hF.inverse hu)).congr_of_eventuallyEq
  filter_upwards [hi, eventually_all.mpr he] with z hz he
  have hp : V z * columns f z = columns g z := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, mulVec_single_one, mulVec_single_one]
    exact he j
  rw [Pi.mul_apply, ← hp, Matrix.mul_assoc, Ring.mul_inverse_cancel _ hz, Matrix.mul_one]

end Kpz.Profile.Scatter
