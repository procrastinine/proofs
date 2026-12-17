import Kpz.ThermalCurrent.VertexScaledPair
import Kpz.Yangian.HighRapidity
import Kpz.ThermalCurrent.VertexFlow

/-!
# Spectral calculus for a pair resolution

The orthogonal projections of a pair spectrum give a star algebra
map from the finite list of labels to matrices. This map is contractive
and commutes with the exponential.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {J : Type*} [Fintype J] {S : PairSpectrum A V J}
    {g : J → ℕ} {R : Gate α d} {σ B : ℝ} {L : ℕ}

def spectralHom (S : PairSpectrum A V J) : (J → ℂ) →⋆ₐ[ℂ] PairM α (Fin d) :=
  { AlgHom.ofLinearMap
      (show (J → ℂ) →ₗ[ℂ] PairM α (Fin d) from
        { toFun := S.op
          map_add' := fun f g => by
            simp only [PairSpectrum.op,Pi.add_apply,add_smul,Finset.sum_add_distrib]
          map_smul' := fun c f => by
            simp only [PairSpectrum.op,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
              RingHom.id_apply] })
      (by exact (S.op_const 1).trans (one_smul _ _)) (fun f g => (S.op_mul f g).symm) with
    map_star' := fun f => (S.op_star f).symm }

theorem spectral_norm (S : PairSpectrum A V J) (hB : 0 ≤ B) {z : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ B) : ‖spectralHom S z‖ ≤ B :=
  (NonUnitalStarAlgHom.norm_apply_le (spectralHom S) z).trans
    ((pi_norm_le_iff_of_nonneg hB).mpr hz)

theorem spectral_scaled (S : PairSpectrum A V J) (σ : ℝ) :
    spectralHom S (fun j => ((S.x j / σ : ℝ):ℂ)) = scaledPair A V σ := by
  change S.op _ = _
  rw [scaledPair,← S.coupling_op]
  simp only [PairSpectrum.op,Finset.smul_sum,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_inv_mul,mul_smul]

theorem spectral_exp (S : PairSpectrum A V J) (z : J → ℂ) :
    spectralHom S (fun j => Complex.exp (z j)) = NormedSpace.exp (spectralHom S z) := by
  have he : (fun j => Complex.exp (z j)) = NormedSpace.exp z := by
    rw [Pi.exp_def,← Complex.exp_eq_exp_ℂ]
  rw [he]
  exact NormedSpace.map_exp_of_mem_ball (𝕂:=ℂ) (spectralHom S)
    (spectralHom S).toLinearMap.continuous_of_finiteDimensional z
    ((NormedSpace.expSeries_radius_eq_top ℂ (J → ℂ)).symm ▸ edist_lt_top _ _)

end Sparse
end Kpz.ThermalCurrent
