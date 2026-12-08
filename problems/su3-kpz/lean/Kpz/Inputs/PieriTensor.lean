import Kpz.Inputs.SymPowerIrrep
import Kpz.Inputs.PieriCoordinates
import Kpz.Inputs.PieriPolynomials
import TauCeti.Algebra.Lie.GeneralLinear.Standard

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open Kpz.Lax TauCeti Matrix Polynomial
open scoped TensorProduct

namespace Kpz.Inputs

open Kpz.CurrentBound Kpz.Rows.Finite

private def standardIrrepEquiv {d : ℕ} (hd : 1 ≤ d) :
    (Fin d → ℂ) ≃ₗ⁅ℂ, Gl d⁆ ShapeModule d (rowShape 1) := by
  letI : NeZero d := ⟨by omega⟩
  letI := isIrreducible_pi (K := ℂ) (n := Fin d)
  have hweight : (fun i : Fin d => ((rowShape 1).rowLen i : ℂ)) = Pi.single 0 1 := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [rowShape]
    · have hn : ¬(i:ℕ) < 1 := fun h => hi (Fin.ext (by change (i:ℕ) = 0; omega))
      simp [rowShape, hn, Pi.single_eq_of_ne hi]
  apply Nonempty.some
  apply nonempty_lieModuleEquiv_glIrreducible (isGlDominantIntegral_rowLen (rowShape 1))
  rw [hweight]
  exact isGlHighestWeightVector_pi_single Fin.zero_le

/-- Both spectral identities in the product coordinates of the KPZ model. -/
theorem concrete_pieri_identities {d s t : ℕ} (hd : 1 ≤ d) :
    let α := SymIdx d s
    let β := SymIdx d t
    let g (a b : Fin d) := auxHom α β ((symRep d s).g a b) + siteHom α β ((symRep d t).g a b)
    let J (a b : Fin d) := auxHom (α × β) (Fin d) (g a b) + siteHom (α × β) (Fin d) (single a b 1)
    aeval (icCas g) (nodP d (s+t) (icS s t)) = 0 ∧ ∀ l,
      aeval (icCas J) (boxP d (s+t) l) *
        auxHom (α × β) (Fin d) (aeval (icCas g) (nodP d (s+t) ((icS s t).erase l))) = 0 := by
  intro α β g J
  let es : (α → ℂ) ≃ₗ[ℂ] ShapeModule d (rowShape s) := (symIrrepEquiv hd).toLinearEquiv
  let et : (β → ℂ) ≃ₗ[ℂ] ShapeModule d (rowShape t) := (symIrrepEquiv hd).toLinearEquiv
  let e₀ := (standardIrrepEquiv hd).toLinearEquiv
  let e := coordTensor es et
  let f := coordTensor e e₀
  have h (a b : Fin d) (v : α × β → ℂ) :
      e ((g a b).mulVec v) = ⁅single a b (1:ℂ), e v⁆ :=
    coordTensor_generator es et a b _ _ (symIrrepEquiv_generator hd a b) (symIrrepEquiv_generator hd a b) v
  have hJ (a b : Fin d) (v : (α × β) × Fin d → ℂ) :
      f ((J a b).mulVec v) = ⁅single a b (1:ℂ), f v⁆ :=
    coordTensor_generator e e₀ a b _ _ (h a b)
      (fun w => (standardIrrepEquiv hd).map_lie' (x := single a b 1) (m := w)) v
  have hc := matrixTransport_casimir e g h
  have hj := matrixTransport_casimir f J hJ
  constructor
  · apply (matrixTransport e).injective
    rw [← aeval_algHom_apply, hc, map_zero]
    exact row_casimir_annihilator hd
  · intro l
    apply (matrixTransport f).injective
    rw [map_mul, ← aeval_algHom_apply, hj, map_zero]
    change _ * matrixTransport (coordTensor e e₀) (auxHom _ _ _) = _
    rw [coordTensor_aux, ← aeval_algHom_apply, hc]
    exact row_joint_casimir_annihilator hd

end Kpz.Inputs
