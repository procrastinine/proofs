import Kpz.ThermalTransport.JointBlock

/-!
# Thermal norm of a register observable

We use the uncentered norm for estimates on the product of the finite
Gibbs state and the tracial register. A single unitary gate and its
inverse have a bounded cost in this norm, independent of the volume
and the register dimension.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    (η : Bond d) (β : ℝ) (M N : Joint α d (n+1))

def thermal := Real.sqrt (gibbs (free η α n) β (Mᴴ*M)).re

theorem thermal_nonneg : 0 ≤ thermal η β M := Real.sqrt_nonneg _

variable [Nonempty α]

theorem thermal_sq :
    thermal η β M ^ 2 = (gibbs (free η α n) β (Mᴴ*M)).re :=
  Real.sq_sqrt (gibbs_nonneg _ _ _ (free_herm η))

theorem thermal_eq :
    thermal η β M = ‖Weighted.rep (free η α n) β M‖ /
      Real.sqrt (partition (free η α n) β).re := by
  rw [thermal,gibbs_norm_sq _ _ _ (free_herm η),Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem thermal_sum {ι : Type} (s : Finset ι) (f : ι → Joint α d (n+1)) :
    thermal η β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, thermal η β (f i) := by
  simp_rw [thermal_eq,map_sum]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)

theorem thermal_sub :
    thermal η β (M-N) ≤ thermal η β M + thermal η β N := by
  rw [thermal_eq,thermal_eq,thermal_eq,map_sub,← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem thermal_add :
    thermal η β (M+N) ≤ thermal η β M + thermal η β N := by
  rw [thermal_eq,thermal_eq,thermal_eq,map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem thermal_left :
    thermal η β (M*N) ≤ ‖M‖ * thermal η β N := by
  rw [thermal_eq,thermal_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Weighted.left _ _ _ _) (Real.sqrt_nonneg _)

theorem thermal_right :
    thermal η β (M*N) ≤ ‖imaginary (free η α n) (β/2) N‖ * thermal η β M := by
  rw [thermal_eq,thermal_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Weighted.right _ _ _ _) (Real.sqrt_nonneg _)

theorem joint_imaginary_bound {i : Fin (n+1)} (h : OnSite i M) :
    ‖imaginary (free η α n) β M‖ ≤ 2 * (‖M‖ * localityFactor η β) := by
  let P (r : ℕ) := siteHom α (Cfg d (n+1)) (nearH η i r)
  have hp : Layers (fun r => β • P r) M (4*|β| * ‖η.h‖) := by
    constructor
    · intro r
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,norm_sub_rev]
      unfold P
      rw [← map_sub]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((norm_siteHom _ _).trans (norm_nearH_step η i r)) (abs_nonneg _))
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    · intro r
      unfold P
      rw [← smul_sub,← map_sub]
      refine (h _ ?_).symm.smul_left _
      intro a b
      rw [siteMU_E]
      refine (shell_commutes η i r fun j hj => comm_loc_of_ne ?_ (eu a b)).eq
      intro he
      subst j
      simp [offset] at hj
    · intro r
      unfold P
      rw [← smul_sub,← map_sub]
      exact ((((shell_commutes η i r fun _ hj => nearH_away η i hj).symm.map
        (siteHom α _)).smul_left β).smul_right β)
  have he := hp.bounded n
  unfold P at he
  rw [nearH_zero,map_zero,smul_zero,norm_zero,mul_zero,zero_add,imaginary_scale,nearH_full] at he
  exact he

theorem gate_cost (R : Gate α d) (i : Fin (n+1)) :
    thermal η β ((R.Rg i)ᴴ * M * R.Rg i) ≤
      2 * localityFactor η (β/2) * thermal η β M := by
  have hu := Matrix.l2_opNorm_conjTranspose_mul_self (R.Rg i)
  rw [(R.Rg_unitary i).1,norm_one] at hu
  have he : ‖R.Rg i‖ = 1 := by nlinarith [norm_nonneg (R.Rg i)]
  have hs : OnSite i (R.Rg i) := fun A hA =>
    (R.commute_siteHom_Rg (j := i) (Y := A) (fun a b => hA a b)).1.symm
  have h := joint_imaginary_bound η (β/2) (R.Rg i) hs
  rw [he,one_mul] at h
  have hl := thermal_left η β (R.Rg i)ᴴ M
  rw [Matrix.l2_opNorm_conjTranspose,he,one_mul] at hl
  exact (thermal_right _ _ _ _).trans
    (mul_le_mul h hl (thermal_nonneg _ _ _) (mul_nonneg (by norm_num) (localityFactor_pos _ _).le))

end Kpz.ThermalTransport.Auxiliary
