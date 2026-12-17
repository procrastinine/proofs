import Kpz.ThermalRegister.Transfer
import Kpz.ThermalTransport.RegisterGap

/-!
# Exact multiplication across independent intervals

The transfer acts on a register test, so the order in which tests
are propagated is opposite to the order in which observables are
scattered. The proof uses a matrix-unit expansion at the cut and
requires no symmetry.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


theorem lift_site_left (F : Module.End ℂ (Matrix α α ℂ)) (P : Matrix ι ι ℂ)
    (Z : Matrix (α × ι) (α × ι) ℂ) :
    liftL F (siteHom α ι P * Z) = siteHom α ι P * liftL F Z :=
  blkM_ext fun a b => by
    simp only [siteHom_apply, blkM_liftL, blkM_onekron_mul, map_sum, map_smul]

theorem lift_aux (F : Module.End ℂ (Matrix α α ℂ)) (X : Matrix α α ℂ) :
    liftL F (auxHom α ι X) = auxHom α ι (F X) := liftL_kron _ _ _

theorem trace_block (M : Matrix (α × ι) (α × ι) ℂ) (a b : α) :
    trR M a b = ntr (block a b M) := rfl

variable {n m : ℕ} [NeZero d]

theorem pad_lift (F : Module.End ℂ (Matrix α α ℂ)) {r o : ℕ} (h : o+n ≤ r)
    (X : Joint α d n) :
    liftL F (pad r o X) = pad r o (liftL F X) := by
  rw [decompose X]
  simp only [← liftLin_apply, map_sum, pad_mul _ _ h, pad_site, pad_aux]
  simp only [liftLin_apply, lift_site_left, lift_aux, pad_mul _ _ h, pad_site, pad_aux]

theorem trace_parts (X Z : Joint α d m) (Y : Joint α d n) :
    trR (pad (n+m) n X * pad (n+m) 0 Y * pad (n+m) n Z) =
    trR (X * auxHom α _ (trR Y) * Z) := by
  ext a b
  simp only [trace_block, block_mul, block_pad, Finset.sum_mul, ntr_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ntr (back n m (block a j X) * front n m (block j i Y) * back n m (block i b Z)) = _
  rw [(commute_parts _ _).symm.eq, Matrix.mul_assoc, ← back_mul, ← tensor_eq, tensor_ntr,
    block_aux, trace_block, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, ntr_smul]

variable [Nonempty α]
variable (R : Gate α d) (P : Obs d n) (Q : Obs d m)
  (F : Module.End ℂ (Matrix α α ℂ))

private theorem regroup (L H X B S T : Joint α d (n+m)) (hc : Commute H B)
    (hd : Commute T Hᴴ) :
    L * H * (B * X) * (S * T) * (L * H)ᴴ =
    L * B * (H * X * S * Hᴴ) * (T * Lᴴ) := by
  rw [conjTranspose_mul, Matrix.mul_assoc L H, ← Matrix.mul_assoc H B, hc.eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T Hᴴ, hd.eq, Matrix.mul_assoc]

theorem trace_step_product (B : Obs d m) (X : Matrix α α ℂ) :
    vadj (R.Ug (r := n+m)) (liftL F
      (extendLeft R (n+m) n (siteHom α _ B * auxHom α _ X)) * siteHom α _ (tensor P Q)) =
    vadj (R.Ug (r := m)) (liftL (transfer R.Ug P F)
      (siteHom α _ B * auxHom α _ X) * siteHom α _ Q) := by
  have hg : R.Ug (r := n+m) = pad (n+m) n (R.Ug (r := m)) * R.Uk n := by
    rw [← R.Uk_eq_Ug, pad_split R le_rfl, pad_prefix R (by omega)]
  have hx : registerSweep R X n = vcj (R.Ug (r := n)) X := rfl
  rw [vadj_apply, vadj_apply, extendLeft_product R B X le_rfl, hx, lift_site_left,
    pad_lift _ (by omega), tensor, map_mul, hg, ← Matrix.mul_assoc, lift_site_left,
    lift_aux, transfer_apply, vadj_apply]
  have he := trace_parts (R.Ug * siteHom α _ B) (siteHom α _ Q * R.Ugᴴ)
    (R.Ug * liftL F (vcj R.Ug X) * siteHom α _ P * R.Ugᴴ)
  simp only [pad_mul _ _ le_rfl, pad_mul _ _ (by omega : 0+n ≤ n+m), pad_site, pad_star,
    pad_prefix R (by omega : n ≤ n+m)] at he
  rw [regroup _ _ _ _ _ _ (commute_prefix R B).1.symm (commute_prefix R Q).2]
  simpa only [Matrix.mul_assoc] using he

theorem trace_step (Y : Joint α d m) :
    vadj (R.Ug (r := n+m)) (liftL F (extendLeft R (n+m) n Y) *
      siteHom α _ (tensor P Q)) =
    vadj (R.Ug (r := m)) (liftL (transfer R.Ug P F) Y * siteHom α _ Q) := by
  rw [decompose Y]
  simp only [← liftLin_apply, map_sum, Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => trace_step_product R P Q F _ _

theorem transfer_compose :
    transfer R.Ug (tensor P Q) F = transfer R.Ug Q (transfer R.Ug P F) := by
  refine LinearMap.ext fun X => ?_
  rw [transfer_apply, transfer_apply]
  have he : vcj (R.Ug (r := n+m)) X =
      extendLeft R (n+m) n (vcj (R.Ug (r := m)) X) := register_decomposition R X
  rw [he, trace_step]

end Kpz.ThermalRegister
