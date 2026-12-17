import Kpz.ThermalVertex.Equation
import Kpz.ThermalCurrent.VertexNorm
import Kpz.Experiment.TwistBound

/-!
# Size of a single Yangian vertex

The commutator of the invariant coupling with a physical spin is
linear in the auxiliary generators. Its bound also applies after a
linear operation on the joint matrix, provided that operation is
controlled on the mixed tensors of generators.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {κ α β : Type}
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Rep G α} {V : Rep G κ} {u t : ℝ}

theorem norm_jordan (X Y : Mat α) : ‖jordan X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [jordan,norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

theorem norm_trace [Nonempty α] (X : Mat α) : ‖ntr X‖ ≤ ‖X‖ := by
  rw [ntr,mul_comm,← div_eq_mul_inv]
  exact Kpz.Experiment.norm_trace_div_card_le _

theorem tensor_product (X : Mat α) (Y : Mat κ) :
    X ⊗ₖ Y = auxHom α κ X * siteHom α κ Y := by
  rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem tensor_norm (X : Mat α) (Y : Mat κ) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [tensor_product]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (norm_register _) (norm_siteHom _ _) (norm_nonneg _) (norm_nonneg _))

def scale (V : Rep G κ) :=
  ‖fun a => ∑ b, ∑ c, ‖Complex.I * (G.f a b c : ℂ)‖ * ‖V.T b‖‖

theorem scale_nonneg (V : Rep G κ) : 0 ≤ scale V := norm_nonneg _

theorem scale_estimate (A : Rep G α) (V : Rep G κ) (a : Fin N)
    (F : PairM α κ →ₗ[ℂ] Mat β) (ht : 0 ≤ t)
    (hf : ∀ b c, ‖F (A.T c ⊗ₖ V.T b)‖ ≤ t * ‖V.T b‖) :
    ‖F (adM (siteR V a) (pairX A V))‖ ≤ scale V * t := by
  have he : adM (siteR V a) (pairX A V) = -adM (pairX A V) (siteR V a) := by
    rw [ad_apply,ad_apply,neg_sub]
  rw [he,map_neg,norm_neg,pair_ad_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((Real.le_norm_self _).trans (norm_le_pi_norm
      (fun a => ∑ b, ∑ c, ‖Complex.I * (G.f a b c : ℂ)‖ * ‖V.T b‖) a)) ht)
  simp only [map_sum,map_smul,Finset.sum_mul]
  refine norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le _ fun c _ => ?_
  rw [norm_smul,mul_assoc,mul_comm ‖V.T b‖]
  exact mul_le_mul_of_nonneg_left (hf b c) (norm_nonneg _)

theorem scale_bound (A : Rep G α) (V : Rep G κ) (a : Fin N) (ht : 0 ≤ t)
    (hA : ∀ b, ‖A.T b‖ ≤ t) :
    ‖adM (siteR V a) (pairX A V)‖ ≤ scale V * t :=
  scale_estimate A V a LinearMap.id ht (fun b c => (tensor_norm (A.T c) (V.T b)).trans
    (mul_le_mul_of_nonneg_right (hA c) (norm_nonneg _)))

theorem derivative_bound [NeZero d] [Nonempty α] {W : Rep G (Fin d)} {R : Gate α d}
    (h : GateAt A W u R.R) (hu : u ≠ 0) (ht : 0 ≤ t) (hA : ∀ b, ‖A.T b‖ ≤ t) (a : Fin N) :
    ‖adM (siteR W a) R.R‖ ≤ scale W * t / |u| := by
  rw [le_div_iff₀ (abs_pos.mpr hu),mul_comm,← Real.norm_eq_abs,← Complex.norm_real,
    ← norm_smul,equation h]
  exact (norm_jordan _ _).trans (by rw [norm_unitary R.unit_left,mul_one]; exact scale_bound _ _ _ ht hA)

end Kpz.ThermalVertex
