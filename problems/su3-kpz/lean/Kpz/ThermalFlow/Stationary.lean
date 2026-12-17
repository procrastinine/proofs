import Kpz.ThermalCurrent.VertexQuadraticPhysical
import Kpz.ThermalCurrent.VertexSpectator

/-!
# The incoming density for an irreducible register

A physical cell can contain several spins. The scalar channel on the
register still preserves the trace whenever the rotations commute with
the interaction. Once the part remaining in the register vanishes in
thermal norm, this determines the incoming density at the cut.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

private lemma tested_aux (η : Bond d) (β : ℝ) (M : Joint α d (n+1)) (X : Mat α) :
    ‖ntr (X * contract (freeState η β (n+1)) M)‖ ≤ ‖X‖ * thermal η β M := by
  let L : Mat α →⋆ₐ[ℂ] Joint α d (n+1) :=
    { auxHom α _ with map_star' := fun Y => conjTranspose_auxHom Y |>.symm }
  rw [← contract_left,contract_ntr,freeState_eval,← gibbs_joint]
  refine le_trans ?_ ((thermal_left η β _ M).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le L X) (thermal_nonneg _ _ _)))
  have h := gibbs_cauchy (free η α n) 1 (L X * M) β (free_herm _)
  rw [conjTranspose_one,Matrix.one_mul,Matrix.one_mul,gibbs_one _ _ (free_herm _),
    Complex.one_re,one_mul,← thermal_sq] at h
  exact le_of_sq_le_sq h (thermal_nonneg _ _ _)

private lemma residual_entry {M : ℕ → Σ k, Joint α d (k+1)}
    (hs : Tendsto (fun n => thermal η β (M n).2) atTop (𝓝 0)) (a b : α) :
    Tendsto (fun n => contract (freeState η β ((M n).1+1)) (M n).2 a b) atTop (𝓝 0) := by
  let X := Matrix.single b a (1:ℂ)
  have ht := hs.const_mul ‖X‖
  rw [mul_zero] at ht
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => tested_aux η β (M n).2 X) ht)
  have hw := hz.const_mul (Fintype.card α:ℂ)
  have hc : (Fintype.card α:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [X,ntr,Matrix.trace_single_mul,smul_eq_mul,one_mul,mul_zero,
    mul_inv_cancel_left₀ hc] using hw

open ThermalCurrent.Quadratic.Endpoint

theorem forgets (hf : Fresh η β R)
    (ht : ∀ n X, ntr (contract (freeState η β n) (registerSweep R X n)) = ntr X) :
    Forgets η β R 1 := by
  intro X
  rw [one_mul]
  have h (i j : α) :
      Tendsto (fun n => contract (freeState η β n) (registerSweep R (Matrix.single i j 1) n))
        atTop (𝓝 (ntr (Matrix.single i j 1) • (1 : Mat α))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    apply ThermalRegister.Response.matrix_limit
    intro a b
    have he := residual_entry (M:=fun k => ⟨k,residual (registerSweep R
      (Matrix.single i j 1) (k+1))⟩) (hf i j).tendsto_atTop_zero a b
    simp only [residual_eq,map_sub,contract_site,← contract_ntr,ht,Matrix.sub_apply] at he
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp he)
  rw [Matrix.matrix_eq_sum_single X]
  simp only [registerSweep,map_sum,Finset.mul_sum,Finset.sum_mul,ntr_sum,Finset.sum_smul]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) by
    rw [smul_single,smul_eq_mul,mul_one], ntr_smul,mul_smul]
  simpa only [registerSweep,map_smul,Matrix.mul_smul,Matrix.smul_mul] using
    (h i j).const_smul (X i j)

end Kpz.ThermalFlow
