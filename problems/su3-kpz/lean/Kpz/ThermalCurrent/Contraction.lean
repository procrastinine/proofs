import Kpz.ThermalCurrent.AdjointBlock
import Kpz.ThermalTransport.SweepBlock
import Kpz.ThermalTransport.RegisterState
import Kpz.ThermalState.MarkInvariant
import Kpz.LaxChain.RowCoefficient

/-!
# Averaging a register against a correlated block

Tracing over one interval gives a channel on the register. Contracting
a physical density is linear even when the density comes with insertions.
For invariant densities the channel preserves the normalized trace and
propagates the whole spin multiplet by a single factor.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

/-- Partial expectation, leaving the register open. -/
def contract : Matrix ι ι ℂ →ₗ[ℂ]
    Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun P := {
    toFun M := trR (siteHom α ι P * M)
    map_add' X Y := by rw [Matrix.mul_add, trR_add]
    map_smul' z X := by rw [mul_smul_comm, trR_smul]; rfl }
  map_add' P Q := by
    refine LinearMap.ext fun M => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, Matrix.add_mul, trR_add]
  map_smul' z P := by
    refine LinearMap.ext fun M => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      map_smul, smul_mul_assoc, trR_smul]

variable (P : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι) ℂ)

theorem contract_eq : contract P M = trR (siteHom α ι P * M) := rfl

theorem contract_apply (a b : α) : contract P M a b = ntr (P * block a b M) := by
  rw [contract_eq, trR_apply]
  change ntr (block a b (siteHom α ι P * M)) = _
  rw [block_mul]
  simp [block_site, Matrix.one_apply, ite_smul]

theorem contract_ntr : ntr (contract P M) = ntr (P * ptrA M) := by
  rw [ptrA_blocks, mul_smul_comm, ntr_smul, Finset.mul_sum, ntr_sum]
  simp only [ntr, Matrix.trace, Matrix.diag_apply, contract_apply]

theorem contract_star : contract Pᴴ Mᴴ = (contract P M)ᴴ := by
  rw [contract_eq, contract_eq, ← trR_conjTranspose, conjTranspose_mul,
    conjTranspose_siteHom, siteHom_apply, trR_one_kron_comm]

theorem contract_left (X : Matrix α α ℂ) :
    contract P (auxHom α ι X * M) = X * contract P M := by
  rw [contract_eq, contract_eq, ← Matrix.mul_assoc, ← aux_site_comm, Matrix.mul_assoc,
    auxHom_apply, trR_kron_mul]

theorem contract_right (X : Matrix α α ℂ) :
    contract P (M * auxHom α ι X) = contract P M * X := by
  rw [contract_eq, contract_eq, ← Matrix.mul_assoc, auxHom_apply, trR_mul_kron]

theorem contract_aux (X : Matrix α α ℂ) :
    contract P (auxHom α ι X) = ntr P • X := by
  rw [contract_eq, auxHom_apply, siteHom_apply, trR_kron_mul_kron, Matrix.mul_one,
    Matrix.one_mul]

theorem contract_ad (X : Matrix α α ℂ) {D : Matrix ι ι ℂ} (hc : Commute P D) :
    contract P (adM (auxHom α ι X + siteHom α ι D) M) =
      adM X (contract P M) := by
  have h : contract P (siteHom α ι D * M) = contract P (M * siteHom α ι D) := by
    rw [contract_eq, contract_eq, ← Matrix.mul_assoc, ← map_mul, hc.eq, map_mul,
      Matrix.mul_assoc, siteHom_apply D, trR_one_kron_comm, Matrix.mul_assoc]
  rw [ad_apply, ad_apply, Matrix.add_mul, Matrix.mul_add, map_sub, map_add, map_add,
    h, contract_left, contract_right, add_sub_add_right_eq_sub]

/-- Unitary scattering with a single correlated block as physical input. -/
def channel (U : Matrix (α × ι) (α × ι) ℂ) (ρ : Matrix ι ι ℂ) :
    Module.End ℂ (Matrix α α ℂ) := contract ρ ∘ₗ vcj U

theorem channel_one {U : Matrix (α × ι) (α × ι) ℂ} (hu : Uᴴ * U = 1)
    (hp : ntr P = 1) : channel U P 1 = 1 := by
  change contract P (Uᴴ * auxHom α ι 1 * U) = _
  rw [map_one, Matrix.mul_one, hu, ← map_one (auxHom α ι), contract_aux, hp, one_smul]

theorem channel_covariant {U : Matrix (α × ι) (α × ι) ℂ} (hu : Uᴴ * U = 1)
    {D : Fin N → Matrix ι ι ℂ}
    (hg : ∀ b, Commute U (auxHom α ι (A.T b) + siteHom α ι (D b)))
    (hp : ∀ b, Commute P (D b)) : Covariant A (channel U P) := by
  intro b
  refine LinearMap.ext fun X => ?_
  change contract P (vcj U (adM (A.T b) X)) = adM (A.T b) (contract P (vcj U X))
  rw [vcj_adM (D := D) hu (mul_eq_one_comm.mp hu) (fun j => (hg j).eq)]
  exact contract_ad P _ _ (hp b)

variable {R : Gate α d}

/-- Conservation on one vertex implies conservation through any interval. -/
theorem sweep_commutes {Q : Matrix α α ℂ} {q : One d}
    (hc : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q)) (l : ℕ) :
    Commute R.Ug (auxHom α (Cfg d l) Q + siteHom α _ (Block.sumSpin q l)) := by
  have h (j : Fin l) : Commute (R.Rg j)
      (auxHom α (Cfg d l) Q + siteHom α _ (Block.sumSpin q l)) := by
    have hj := (hc.map (thA j))
    rw [map_add, thA_aux, thA_site] at hj
    unfold Block.sumSpin
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_add, ← add_assoc, map_sum]
    refine Commute.add_right hj ?_
    rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (R.commute_siteHom_Rg (loc_comm_eu (Finset.mem_erase.mp hi).1 q)).1.symm.eq
  have ht (k : ℕ) (hk : k ≤ l) : Commute (R.Uk k)
      (auxHom α (Cfg d l) Q + siteHom α _ (Block.sumSpin q l)) := by
    induction k with
    | zero => exact Commute.one_left _
    | succ k ih =>
      rw [R.Uk_succ (by omega)]
      exact (h _).mul_left (ih (by omega))
  rw [← R.Uk_eq_Ug]
  exact ht l le_rfl

/-- Rotational symmetry of a scattering vertex. -/
def Rotates (R : Gate α d) (A : Rep G α) (V : Rep G (Fin d)) :=
  ∀ b, Commute R.R (auxHom α (Fin d) (A.T b) + siteHom α (Fin d) (V.T b))

theorem Rotates.covariant (h : Rotates R A V) {ρ : Obs d n}
    (hp : Block.SpinInvariant V ρ) : Covariant A (channel R.Ug ρ) :=
  channel_covariant ρ R.Ug_unitary.1 (D := fun b => Block.sumSpin (V.T b) n)
    (fun b => sweep_commutes (h b) n) hp

theorem Rotates.trace (h : Rotates R A V) (S : LaxData.Sectors A.T) {ρ : Obs d n}
    (hp : Block.SpinInvariant V ρ) (hn : ntr ρ = 1) (M : Matrix α α ℂ) :
    ntr (contract ρ (registerSweep R M n)) = ntr M :=
  (h.covariant hp).trace S (channel_one ρ R.Ug_unitary.1 hn) M

theorem Rotates.spin (h : Rotates R A V) (S : LaxData.Sectors A.T) (ha : A.cT ≠ 0)
    {ρ : Obs d n} (hp : Block.SpinInvariant V ρ) :
    ∃ z : ℂ, ∀ v, contract ρ (registerSweep R (A.act v) n) = z • A.act v :=
  (h.covariant hp).act S ha

end Kpz.ThermalCurrent
