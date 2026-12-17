import Kpz.ThermalRegister.KernelChain
import Kpz.ThermalTransport.RightExtension

/-!
# Test propagation in reverse scattering order

The opposite sweep factors over the same Gibbs blocks, even without
a reflection symmetry. A prefix test commutes with all the suffix
gates, and tracing the suffix first identifies the inner transfer.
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


variable {n m : ℕ} [NeZero d]

theorem trace_parts_right (X Z : Joint α d n) (Y : Joint α d m) :
    trR (pad (n+m) 0 X * pad (n+m) n Y * pad (n+m) 0 Z) =
    trR (X * auxHom α _ (trR Y) * Z) := by
  ext a b
  simp only [trace_block, block_mul, block_pad, Finset.sum_mul, ntr_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change ntr (front n m (block a j X) * back n m (block j i Y) * front n m (block i b Z)) = _
  rw [Matrix.mul_assoc, (commute_parts _ _).symm.eq, ← Matrix.mul_assoc, ← front_mul,
    ← tensor_eq, tensor_ntr, block_aux, trace_block, mul_smul_comm, Matrix.mul_one,
    smul_mul_assoc, ntr_smul, mul_comm]

variable [Nonempty α]
variable (R : Gate α d) (P : Obs d n) (Q : Obs d m)
  (F : Module.End ℂ (Matrix α α ℂ))

lemma rightRegister_eq (X : Matrix α α ℂ) :
    rightRegister R X n = vcj (R.Ug (r:=n))ᴴ X := by
  rw [rightRegister, vcj_apply, conjTranspose_conjTranspose, auxHom_apply]

theorem trace_reverse_product (B : Obs d n) (X : Matrix α α ℂ) :
    vadj (R.Ug (r := n+m))ᴴ (liftL F
      (extendRight R (n+m) m (siteHom α _ B * auxHom α _ X)) * siteHom α _ (tensor P Q)) =
    vadj (R.Ug (r := n))ᴴ (liftL (transfer R.Ugᴴ Q F)
      (siteHom α _ B * auxHom α _ X) * siteHom α _ P) := by
  have hg : R.Ug (r := n+m) = R.Pk n m * pad (n+m) 0 (R.Ug (r := n)) := by
    rw [← R.Uk_eq_Ug, pad_split R le_rfl, pad_full R le_rfl]
  rw [vadj_apply, vadj_apply, extendRight_product R le_rfl, rightRegister_eq, lift_site_left,
    pad_lift _ le_rfl, tensor, (commute_parts P Q).eq, map_mul, hg, ← Matrix.mul_assoc,
    lift_site_left, lift_aux, transfer_apply, vadj_apply]
  have he := trace_parts_right (R.Ugᴴ * siteHom α _ B) (siteHom α _ P * R.Ug)
    (R.Ugᴴ * liftL F (vcj R.Ugᴴ X) * siteHom α _ Q * R.Ug)
  simp only [pad_mul _ _ le_rfl, pad_mul _ _ (by omega : 0+n ≤ n+m), pad_site, pad_star,
    pad_full R le_rfl] at he
  rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  have hc := (commute_suffix R (n:=n+m) (prefix_before B) m).2.symm
  have hd := (commute_suffix R (n:=n+m) (prefix_before P) m).1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.Pk n m)ᴴ (siteHom α _ _), hc.eq,
    ← Matrix.mul_assoc (siteHom α _ _) (R.Pk n m), hd.eq]
  simpa only [Matrix.mul_assoc] using he

theorem trace_reverse (Y : Joint α d n) :
    vadj (R.Ug (r := n+m))ᴴ (liftL F (extendRight R (n+m) m Y) *
      siteHom α _ (tensor P Q)) =
    vadj (R.Ug (r := n))ᴴ (liftL (transfer R.Ugᴴ Q F) Y * siteHom α _ P) := by
  rw [decompose Y]
  simp only [← liftLin_apply, map_sum, Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => trace_reverse_product R P Q F _ _

theorem transfer_reverse_compose :
    transfer R.Ugᴴ (tensor P Q) F = transfer R.Ugᴴ P (transfer R.Ugᴴ Q F) := by
  refine LinearMap.ext fun X => ?_
  rw [transfer_apply, transfer_apply, ← rightRegister_eq, ← rightRegister_eq,
    rightRegister_step R X n m, trace_reverse]

variable {e : ℕ} [NeZero e] {ξ : Bond e} {Q : Gate α e} {β : ℝ}

section
variable (h : SymmetricBlocks A ξ β Q)
include h

theorem SymmetricBlocks.transfer_chain_reverse (js : List ℕ) (f : Fin (Sec.k+1) → ℝ) (hf : f 0 = 0) :
    transfer Q.Ugᴴ (chain ξ β js).mat (sectorTest Sec f) =
      sectorTest Sec (propagate (reverseKernel (A:=A) ξ β Q Sec) f js) := by
  induction js with
  | nil =>
    change transfer (Q.Ug (r:=0))ᴴ 1 (sectorTest Sec f) = sectorTest Sec f
    rw [← Q.Uk_eq_Ug, Gate.Uk, conjTranspose_one, transfer_one]
  | cons j js ih =>
    change transfer Q.Ugᴴ (tensor (state ξ β j) (chain ξ β js).mat) _ = _
    have hz : propagate (reverseKernel (A:=A) ξ β Q Sec) f js 0 = 0 := by
      cases js with
      | nil => exact hf
      | cons k ks => exact (h.single k).inverse.kill_zero _
    rw [transfer_reverse_compose, ih, (h.single j).inverse.kill hz]
    rfl

theorem SymmetricBlocks.chain_reverse_kernel (js : List ℕ) (i : Fin (Sec.k+1)) :
    ∑ j, killed (A:=A) Sec Q.Ugᴴ (chain ξ β js).mat i j =
      propagate (reverseKernel (A:=A) ξ β Q Sec) (active (A:=A) Sec) js i := by
  have hz : active (A:=A) Sec 0 = 0 := by simp [active]
  have heq := h.transfer_chain_reverse (Sec:=Sec) js _ hz
  rw [(h.product js).inverse.kill hz] at heq
  rw [← killed_active, sectorTest_injective Sec heq]

end

variable {R} {η : Bond d} (he : η.h = toCfg S.h) (hr : Rotates R A S.V) (β : ℝ)
include he hr

theorem transfer_chain_reverse (js : List ℕ) (f : Fin (Sec.k+1) → ℝ) (hf : f 0 = 0) :
    transfer R.Ugᴴ (chain η β js).mat (sectorTest Sec f) =
      sectorTest Sec (propagate (reverseKernel (A:=A) η β R Sec) f js) :=
  (symmetric_blocks he hr β).transfer_chain_reverse js f hf

theorem chain_reverse_kernel (js : List ℕ) (i : Fin (Sec.k+1)) :
    ∑ j, killed (A:=A) Sec R.Ugᴴ (chain η β js).mat i j =
      propagate (reverseKernel (A:=A) η β R Sec) (active (A:=A) Sec) js i :=
  (symmetric_blocks he hr β).chain_reverse_kernel js i

end Kpz.ThermalRegister
