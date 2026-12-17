import Kpz.ThermalCurrent.VertexScaledPair
import Kpz.ThermalCurrent.SparseLift
import Kpz.ThermalRegister.JointReality

/-!
# Extracting an auxiliary spin from the pair coupling

The one-site trace identifies each auxiliary generator. This gives
both its norm at a prescribed scale and its transformation under a
compatible conjugation on the pair.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

open Kpz.ThermalRegister Kpz.Rows.Finite
open scoped MatrixOrder ComplexOrder

theorem pair_contract (A : Rep G α) (V : Rep G (Fin d)) (v : Fin N → ℝ) :
    contract (V.act v) (pairX A V) = (V.cT:ℂ) • A.act v := by
  rw [pairX,map_sum]
  conv_rhs => rw [Rep.act,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [contract_eq,siteHom_apply,trR_kron_mul_kron,Matrix.one_mul,ntr_mul_comm,
    V.ntr_T_mul_act,mul_smul,smul_comm (v b:ℂ)]

theorem pair_twist_aux {W : Matrix α α ℂ} {θ : One d} {y : Fin N → ℝ}
    (hv : V.cT ≠ 0) (hw : W * Wᴴ = 1) (hu : θ * θᴴ = 1)
    (hz : twist (W ⊗ₖ θ) (pairX A V) = pairX A V)
    (hq : twist θ (V.act y) = V.act y) :
    twist W (A.act y) = A.act y := by
  have h := twist_contract hw hu (V.act y) (pairX A V)
  rw [hq,hz,pair_contract,twist_smul,Complex.star_def,Complex.conj_ofReal] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hv) h

theorem scaledSpin [NeZero d] {s B : ℝ} (hv : V.cT ≠ 0)
    (hb : ‖scaledPair A V s‖ ≤ B) (a : Fin N) :
    ‖(s:ℂ)⁻¹ • A.T a‖ ≤ liftCost V * B := by
  have ha : ‖V.T a‖ ≤ Turn.cost V :=
    single_le_sum (f := fun b => ‖V.T b‖) (fun _ _ => norm_nonneg _) (mem_univ a)
  have he : contract (V.T a) (scaledPair A V s) = (V.cT:ℂ) • ((s:ℂ)⁻¹ • A.T a) := by
    rw [scaledPair,map_smul,← V.act_single a,pair_contract,A.act_single,smul_comm]
  have hz : (V.cT:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have h := contract_norm (show (0 : One d) ≤ 1 from zero_le_one) ntr_one
    (siteHom α _ (V.T a) * scaledPair A V s)
  rw [contract_eq,map_one,Matrix.one_mul] at h
  have hp : ‖contract (V.T a) (scaledPair A V s)‖ ≤ Turn.cost V * B :=
    h.trans ((norm_mul_le ..).trans (mul_le_mul ((norm_siteHom _ _).trans ha)
      hb (norm_nonneg _) (Turn.cost_nonneg _)))
  have hl := mul_le_mul_of_nonneg_left hp (norm_nonneg (V.cT:ℂ)⁻¹)
  rw [← norm_smul,he,inv_smul_smul₀ hz,← mul_assoc] at hl
  exact hl

end Sparse
end Kpz.ThermalCurrent
