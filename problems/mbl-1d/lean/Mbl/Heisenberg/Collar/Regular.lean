module

public import Mbl.Heisenberg.Collar.Family

/-!
# Analytic variation of the isolated rotation

We use one complex parameter at a time, allowing simultaneous variation
of the field and all exchange coefficients. The bounds apply on the
whole common domain, including along paths where some bonds vanish.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

structure Path (u : ℝ) (D : Set ℂ) (f : ℂ → Point) : Prop where
  isOpen : IsOpen D
  allowed : ∀ z ∈ D, Allowed u (f z)
  field : DifferentiableOn ℂ (fun z => (f z).z) D
  bonds : ∀ i, DifferentiableOn ℂ (fun z => (f z).bond i) D

/-- A uniform bound uᵈ together with analyticity along every complex path. -/
structure Regular (u : ℝ) {Λ : Finset ℤ} (F : Point → Op Λ) (d : ℤ) : Prop where
  diff : ∀ {D f}, Path u D f → DifferentiableOn ℂ (fun z => F (f z)) D
  bound : ∀ x, Allowed u x → ‖F x‖ ≤ u^d

variable {u : ℝ} {Λ Γ : Finset ℤ} {p : Base}
    {D : Set ℂ} {f : ℂ → Point} {F G : Point → Op Λ} {a b d : ℤ}

lemma diff_embed (k : Λ ⊆ Γ) {A : ℂ → Op Λ} (ha : DifferentiableOn ℂ A D) :
    DifferentiableOn ℂ (fun z => embed k (A z)) D :=
  (embed k).toAlgHom.toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn ha

namespace Regular

lemma add (hf : Regular u F a) (hg : Regular u G b) (hu : Large u)
    (ha : a < d) (hb : b < d) :
    Regular u (fun x => F x + G x) d :=
  ⟨fun h => (hf.diff h).add (hg.diff h),fun x h => (norm_add_le _ _).trans
    (hu.plus (hf.bound x h) (hg.bound x h) ha hb)⟩

lemma sub (hf : Regular u F a) (hg : Regular u G b) (hu : Large u)
    (ha : a < d) (hb : b < d) :
    Regular u (fun x => F x - G x) d :=
  ⟨fun h => (hf.diff h).sub (hg.diff h),fun x h => (norm_sub_le _ _).trans
    (hu.plus (hf.bound x h) (hg.bound x h) ha hb)⟩

lemma lift (hf : Regular u F a) (k : Λ ⊆ Γ) : Regular u (fun x => embed k (F x)) a :=
  ⟨fun h => diff_embed k (hf.diff h),fun x h => (norm_embed_le _ _).trans (hf.bound x h)⟩

end Regular

namespace Path

variable (h : Path p.u D f)
include h

lemma coeff (i : ℤ) : DifferentiableOn ℂ (fun z => p.coeff (f z) i) D :=
  (differentiableOn_const _).mul (h.bonds i)

lemma bare (Λ : Finset ℤ) : DifferentiableOn ℂ (fun z => p.bare Λ (f z)) D :=
  (differentiableOn_const _).add (h.field.smul (differentiableOn_const _))

lemma perturb (Λ : Finset ℤ) : DifferentiableOn ℂ (fun z => p.perturb Λ (f z)) D := by
  refine (h.field.smul (differentiableOn_const (fieldOp Λ p.v))).add ?_
  exact DifferentiableOn.fun_sum fun i _ =>
    (h.coeff (p := p) i).smul (differentiableOn_const _)

lemma model (Λ : Finset ℤ) : DifferentiableOn ℂ (fun z => p.model Λ (f z)) D :=
  (differentiableOn_const _).add (h.perturb Λ)

lemma forward (hv : Valid p Λ) : DifferentiableOn ℂ (fun z => p.forward Λ (f z)) D :=
  diff_columns h.isOpen (h.perturb Λ) hv.gaps (fun z hz => hv.small (h.allowed z hz))

lemma backward (hv : Valid p Λ) : DifferentiableOn ℂ (fun z => p.backward Λ (f z)) D :=
  diff_rows h.isOpen (h.perturb Λ) hv.gaps (fun z hz => hv.small (h.allowed z hz))

end Path

lemma Valid.regular_correction (h : Valid p Λ) : Regular p.u (p.correction Λ) 8 := by
  refine ⟨?_,fun _ hx => h.correction_bound hx⟩
  intro D f hf
  exact (((hf.backward h).mul (hf.model Λ)).mul (hf.forward h)).sub (hf.bare Λ)

lemma Valid.regular_boundary (h : Valid p Λ) (k : Λ ⊆ Γ) (i : ℤ) :
    Regular p.u (p.boundary k i) 8 := by
  refine ⟨?_,fun _ hx => h.boundary_bound hx k i⟩
  intro D f hf
  exact ((diff_embed k (hf.backward h)).mul
    ((hf.coeff i).smul (differentiableOn_const _))).mul (diff_embed k (hf.forward h))

end Mbl.Heisenberg.Collar
