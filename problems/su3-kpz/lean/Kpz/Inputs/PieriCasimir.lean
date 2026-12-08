import TauCeti.Algebra.Lie.GeneralLinear.Casimir
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Casimir eigenvalues on the summands of an iterated tensor product of Weyl modules. -/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti Matrix Module Polynomial YoungDiagram
open scoped TensorProduct DirectSum

namespace Kpz.Inputs

abbrev Gl (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev ShapeModule (d : ℕ) (μ : YoungDiagram) :=
  glIrreducible d (fun i => (μ.rowLen i : ℂ))

def casimirOp (d : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Gl d) M] [LieModule ℂ (Gl d) M] : Module.End ℂ M :=
  TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Gl d) M (glCasimir ℂ (Fin d))

def shapeCasimir (d : ℕ) (μ : YoungDiagram) : ℂ :=
  ∑ i : Fin d, (μ.rowLen i : ℂ) * ((μ.rowLen i : ℂ) + (d : ℂ) - 1 - 2 * (i : ℂ))

theorem casimirOp_apply {d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Gl d) M] [LieModule ℂ (Gl d) M] (v : M) :
    casimirOp d M v =
      ∑ i : Fin d, ∑ j : Fin d, ⁅single i j (1 : ℂ), ⁅single j i (1 : ℂ), v⁆⁆ :=
  representation_glCasimir_apply ℂ (Fin d) v

theorem casimirOp_map_shape {d : ℕ} {μ : YoungDiagram} {M : Type*} [AddCommGroup M]
    [Module ℂ M] [LieRingModule (Gl d) M] [LieModule ℂ (Gl d) M]
    (f : ShapeModule d μ →ₗ⁅ℂ, Gl d⁆ M) (v : ShapeModule d μ) :
    casimirOp d M (f v) = shapeCasimir d μ • f v := by
  have hw := isGlDominantIntegral_rowLen (R := ℂ) (n := d) μ
  have he := glCasimir_smul_of_isGlHighestWeightVector_of_lieSpan_eq_top ℂ
    (isGlHighestWeightVector_glIrreducibleGenerator hw) (lieSpan_glIrreducibleGenerator_eq_top hw) v
  change casimirOp d _ v = shapeCasimir d μ • v at he
  rw [← map_smul, ← he]
  exact (TauCeti.UniversalEnvelopingAlgebra.map_representation ℂ (Gl d) _ _ f _ v).symm

/-- Additive induction on the irreducible summands supplied by the LR rule. -/
theorem lrInduction {d : ℕ} {lam μ : YoungDiagram}
    (hl : lam.colLen 0 ≤ d) (hm : μ.colLen 0 ≤ d)
    {P : ShapeModule d lam ⊗[ℂ] ShapeModule d μ → Prop}
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ ν : YoungDiagram, ν.colLen 0 ≤ d → LRTableau lam ν μ →
      ∀ f : ShapeModule d ν →ₗ⁅ℂ, Gl d⁆ ShapeModule d lam ⊗[ℂ] ShapeModule d μ,
        ∀ v, P (f v)) (x : ShapeModule d lam ⊗[ℂ] ShapeModule d μ) : P x := by
  classical
  let ι := Σ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ d},
    LRTableau lam (ofPartition ν.1) μ
  let H (i : ι) := ShapeModule d (ofPartition i.1.1)
  let e : (ShapeModule d lam ⊗[ℂ] ShapeModule d μ) ≃ₗ⁅ℂ, Gl d⁆ (⨁ i : ι, H i) :=
    (nonempty_lieModuleEquiv_tensorProduct_glIrreducible d hl hm).some
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  induction y using DirectSum.induction_on with
  | zero => simpa using h0
  | add x y hx hy => simpa only [map_add] using ha _ _ hx hy
  | of p v =>
    exact hs _ p.1.2 p.2 (e.symm.toLieModuleHom.comp (DirectSum.lieModuleOf ℂ ι (Gl d) H p)) v

theorem lr_annihilator {d : ℕ} {lam μ : YoungDiagram}
    (hl : lam.colLen 0 ≤ d) (hm : μ.colLen 0 ≤ d) (p : ℂ[X])
    (h : ∀ ν, ν.colLen 0 ≤ d → LRTableau lam ν μ → p.eval (shapeCasimir d ν) = 0) :
    aeval (casimirOp d (ShapeModule d lam ⊗[ℂ] ShapeModule d μ)) p = 0 := by
  apply LinearMap.ext
  intro x
  change _ = (0 : ShapeModule d lam ⊗[ℂ] ShapeModule d μ)
  induction x using lrInduction hl hm with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs ν hn T f v =>
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) (casimirOp_map_shape f v), h ν hn T, zero_smul]

/-- In a threefold tensor product a first Casimir polynomial can select summands on which
a second, total-Casimir polynomial vanishes. -/
theorem lr_joint_annihilator {d : ℕ} {lam μ κ : YoungDiagram}
    (hl : lam.colLen 0 ≤ d) (hm : μ.colLen 0 ≤ d) (hk : κ.colLen 0 ≤ d)
    (p q : ℂ[X]) (h : ∀ ν, ν.colLen 0 ≤ d → LRTableau lam ν μ →
      p.eval (shapeCasimir d ν) = 0 ∨
        ∀ τ, τ.colLen 0 ≤ d → LRTableau ν τ κ → q.eval (shapeCasimir d τ) = 0) :
    (aeval (casimirOp d ((ShapeModule d lam ⊗[ℂ] ShapeModule d μ) ⊗[ℂ] ShapeModule d κ)) q).comp
        (TensorProduct.map (aeval (casimirOp d (ShapeModule d lam ⊗[ℂ] ShapeModule d μ)) p)
          (LinearMap.id (R := ℂ) (M := ShapeModule d κ))) = 0 := by
  apply TensorProduct.ext'
  intro v z
  change aeval (casimirOp d ((ShapeModule d lam ⊗[ℂ] ShapeModule d μ) ⊗[ℂ] ShapeModule d κ)) q
      ((aeval (casimirOp d (ShapeModule d lam ⊗[ℂ] ShapeModule d μ)) p v) ⊗ₜ[ℂ] z) = 0
  induction v using lrInduction hl hm with
  | h0 => simp
  | ha x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
  | hs ν hn T f u =>
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) (casimirOp_map_shape f u),
      ← TensorProduct.smul_tmul', map_smul]
    rcases h ν hn T with hz | hq
    · rw [hz, zero_smul]
    · let F := TensorProduct.LieModule.map f (LieModuleHom.id : ShapeModule d κ →ₗ⁅ℂ, Gl d⁆ ShapeModule d κ)
      suffices hall : ∀ w : ShapeModule d ν ⊗[ℂ] ShapeModule d κ,
          aeval (casimirOp d _) q (F w) = 0 by
        rw [show aeval (casimirOp d _) q (f u ⊗ₜ[ℂ] z) = 0 by
          simpa only [F, TensorProduct.LieModule.map_tmul, LieModuleHom.id_apply] using hall (u ⊗ₜ[ℂ] z),
          smul_zero]
      intro w
      induction w using lrInduction hn hk with
      | h0 => simp
      | ha x y hx hy => simp [hx, hy]
      | hs τ ht U g w =>
        change aeval (casimirOp d _) q ((F.comp g) w) = 0
        rw [Module.End.aeval_apply_of_mem_apply_eq_smul (p := q) (casimirOp_map_shape (F.comp g) w),
          hq τ ht U, zero_smul]

end Kpz.Inputs
