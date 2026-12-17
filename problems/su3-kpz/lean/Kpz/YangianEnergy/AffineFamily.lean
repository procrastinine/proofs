import Kpz.YangianEnergy.ConservedTilt

/-!
# Affine families of finite Gibbs states

The parameter space is an arbitrary finite-dimensional real vector
space. At each size the Hamiltonian is affine in this parameter,
with conserved perturbations. Its directional derivative inserts
the corresponding charge. This identity keeps repeated derivatives
within the algebra of Gibbs expectations.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology
namespace Thermodynamic



structure AffineFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] where
  base : ∀ n, Mat (ι n)
  field : ∀ n, E →ₗ[ℝ] Mat (ι n)
  herm : ∀ n x, (base n + field n x)ᴴ = base n + field n x
  star : ∀ n v, (field n v)ᴴ = field n v
  commute : ∀ n x v, Commute (base n + field n x) (field n v)
  cost : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ v, ‖field n v‖ ≤ K*n*‖v‖

namespace AffineFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (B : AffineFamily E ι)


def energy (n : ℕ) (x : E) := B.base n + B.field n x

def mean (n : ℕ) (A : Mat (ι n)) (x : E) := (gibbs (B.energy n x) 1 A).re

lemma mean_diff (n : ℕ) (A : Mat (ι n)) : Differentiable ℝ (B.mean n A) := by
  have hE : Differentiable ℝ (B.energy n) :=
    (B.field n).toContinuousLinearMap.differentiable.const_add (B.base n)
  have he : Differentiable ℝ (fun x => weight (B.energy n x) 1) := by
    simp only [weight,one_smul]
    exact (show Differentiable ℝ (NormedSpace.exp (𝔸 := Mat (ι n))) from fun z =>
      (NormedSpace.exp_analytic z).differentiableAt).comp hE.neg
  let tr : Mat (ι n) →L[ℝ] ℂ := (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap
  have ht : Differentiable ℝ (fun x => gibbs (B.energy n x) 1 A) := by
    have hd := tr.differentiable.comp he
    have hs := tr.differentiable.comp (he.mul_const A)
    have hne (x : E) : (tr ∘ fun y => weight (B.energy n y) 1) x ≠ 0 :=
      partition_ne_zero _ 1 (B.herm n x)
    simp only [gibbs,partition,div_eq_mul_inv]
    exact hs.mul (hd.inv hne)
  exact Complex.reCLM.differentiable.comp ht

omit [FiniteDimensional ℝ E] in
lemma mean_hasDerivAt (n : ℕ) (A : Mat (ι n)) (x v : E) :
    HasDerivAt (fun t : ℝ => B.mean n A (x+t • v))
      (-(connected (B.energy n x) 1 (B.field n v) A).re) 0 := by
  have ht := tilt_real_deriv 1 (B.herm n x) (B.star n v) (B.commute n x v) A 0
  simpa only [mean,energy, map_add,map_smul,← add_assoc, tilt, one_smul,
    zero_smul,add_zero] using ht

omit [FiniteDimensional ℝ E] [∀ n, Nonempty (ι n)] in
lemma field_real (n : ℕ) (x v : E) :
    (gibbs (B.energy n x) 1 (B.field n v)).im = 0 := by
  have he := Kpz.ThermalTransport.gibbs_star _ (B.field n v) 1 (B.herm n x)
  rw [B.star] at he
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  unfold energy
  linarith

omit [FiniteDimensional ℝ E] in
lemma path_derivative {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f (x+s • v) v) s := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  exact (hf (x+s • v)).hasFDerivAt.comp_hasDerivAt s hl

lemma mean_fderiv (n : ℕ) (A : Mat (ι n)) (x v : E) :
    fderiv ℝ (B.mean n A) x v =
      B.mean n (B.field n v) x * B.mean n A x - B.mean n (B.field n v * A) x := by
  have h₁ := path_derivative (B.mean_diff n A) x v 0
  rw [zero_smul,add_zero] at h₁
  have h := h₁.unique (B.mean_hasDerivAt n A x v)
  rw [connected,Complex.sub_re,Complex.mul_re,B.field_real,
    zero_mul,sub_zero,neg_sub] at h
  exact h

omit [FiniteDimensional ℝ E] in
lemma mean_norm (n : ℕ) (A : Mat (ι n)) (x : E) :
    |B.mean n A x| ≤ ‖A‖ :=
  (Complex.abs_re_le_norm _).trans (norm_gibbs_le _ _ _ (B.herm n x))

end AffineFamily
end Thermodynamic
end Kpz.Yangian
