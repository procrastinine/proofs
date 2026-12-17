import Kpz.ThermalTransport.SweepBlock

/-!
# From a fresh register to an arbitrary fixed local input

It suffices to remove the nonscalar register after sweeping each
matrix unit through a free interval. Decomposing the seed into its
register blocks puts the spectator on the left of every term. The
thermal estimate for each block then uses only the operator norm
of that spectator.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
namespace Auxiliary

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Nonscalar part in the register. -/
def residual : Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix (α × ι) (α × ι) ℂ :=
  LinearMap.id - (siteHom α ι).toLinearMap.comp ptrAL

theorem residual_eq (M : Matrix (α × ι) (α × ι) ℂ) :
    residual M = M - siteHom α ι (ptrA M) := rfl

theorem residual_site (A : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι) ℂ) :
    residual (siteHom α ι A * M) = siteHom α ι A * residual M := by
  rw [residual_eq,residual_eq,Matrix.mul_sub,Kpz.Rows.Finite.ptrA_siteHom_mul,map_mul]

variable {d n m k o : ℕ} [NeZero d]

theorem residual_pad (A : Joint α d m) :
    residual (pad n o A) = pad n o (residual A) := by
  rw [residual_eq,residual_eq,ptrA_pad,map_sub,pad_site]

variable [Nonempty α] (η : Bond d) (β : ℝ) (R : Gate α d)
    (A : Joint α d (m+1))

theorem extendLeft_blocks (hk : k + (m+1) ≤ n) :
    residual (extendLeft R n k A) =
      ∑ a, ∑ b, siteHom α _ (padL d 0 n k (m+1) (block a b A)) *
        pad n 0 (residual (registerSweep R (Matrix.single a b 1) k)) := by
  conv_lhs => rw [decompose A]
  simp_rw [map_sum,extendLeft_product _ _ _ hk,residual_site,residual_pad]

/-- The part still in the register after k+1 fresh sites. -/
def error (k : ℕ) :=
  thermal η β (residual (extendLeft R (k+1+(m+1)) (k+1) A))

theorem error_le (k : ℕ) :
    error η β R A k ≤ ∑ a, ∑ b, ‖A‖ * (correctionBound η (β/2)^4 *
      thermal η β (residual (registerSweep R (Matrix.single a b 1) (k+1)))) := by
  rw [error,extendLeft_blocks R A le_rfl]
  refine (thermal_sum _ _ _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (thermal_sum _ _ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (thermal_left _ _ _ _).trans (mul_le_mul ?_ ?_ (thermal_nonneg _ _ _) (norm_nonneg _))
  · exact (norm_siteHom _ _).trans ((Kpz.Experiment.norm_padL_le le_rfl _ _).trans
      (norm_block A a b))
  · exact thermal_pad η β (n := k+1+m) (m := k) (by omega) _

end Auxiliary

open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

/-- A summable register error on free Gibbs intervals for each matrix
unit. The block length is k+1. -/
def Fresh (η : Bond d) (β : ℝ) (R : Gate α d) : Prop :=
  ∀ a b : α, Summable (fun k : ℕ => thermal η β
    (residual (registerSweep R (Matrix.single a b 1) (k+1))))

theorem Fresh.summable (h : Fresh η β R) (A : Joint α d (m+1)) :
    Summable (error η β R A) := by
  refine Summable.of_nonneg_of_le (fun _ => thermal_nonneg _ _ _) (error_le η β R A) ?_
  exact summable_sum fun a _ => summable_sum fun b _ =>
    ((h a b).mul_left (correctionBound η (β/2)^4)).mul_left ‖A‖

end Kpz.ThermalTransport
