module

public import Squeezing.WeakAxisAngularTop

@[expose] public section

/-!
# Separating the common precession from the axial bonds
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


variable {γ : ℝ}

def centered (W : Mat N) (γ : ℝ) : Mat N :=
  (1/2:ℝ) • (W - γ • uniform N + (γ/N) • (1:Mat N))

theorem centered_entry (W : Mat N) (γ : ℝ) (i j : Fin N) :
    centered W γ i j = (W i j - γ/N + (if i=j then γ/N else 0))/2 := by
  simp only [centered,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,uniform_apply,
    Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,div_eq_mul_inv]
  ring

theorem centered_symm (hw : W.IsSymm) (γ : ℝ) : (centered W γ).IsSymm :=
  ((hw.sub ((uniform_symm N).smul _)).add (Matrix.isSymm_one.smul _)).smul _

theorem centered_row (γ : ℝ) (i : Fin N) :
    ∑ j, centered W γ i j = ((∑ j, W i j) - γ + γ/N)/2 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  simp only [centered_entry,←sum_div,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
  field_simp

theorem centered_bound (hγ : |γ| ≤ 1) (W : Mat N) (i j : Fin N) :
    |centered W γ i j| ≤ (|W i j|+1/N)/2 := by
  rw [centered_entry,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  split
  · rw [sub_add_cancel]
    exact le_add_of_nonneg_right (by positivity)
  rw [add_zero]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right hγ (by positivity)

theorem centered_regular (hw : Regular W) (hγ : |γ| ≤ 1) : Regular (centered W γ) := by
  have hb (i : Fin N) : ∑ _j : Fin N, (1:ℝ)/N = 1 := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
    simp [hn]
  refine ⟨fun i => by rw [centered_entry,hw.hollow,ite_eq_left rfl]; ring,?_,?_⟩
  · intro i
    refine (sum_le_sum fun j _ => centered_bound hγ W i j).trans ?_
    rw [←sum_div,sum_add_distrib,hb i]
    linarith [hw.rows i]
  intro j
  refine (sum_le_sum fun i _ => centered_bound hγ W i j).trans ?_
  rw [←sum_div,sum_add_distrib,hb j]
  linarith [hw.cols j]

theorem aligned_centered (hn : 0 < N) (hγ : |γ| ≤ 1) :
    |aligned (centered W γ)| ≤ (rowDefect W γ + 1)/8 := by
  have hx : (N:ℝ) ≠ 0 := by positivity
  have he : aligned (centered W γ) = ((∑ i, ((∑ j, W i j)-γ)) + γ)/8 := by
    simp only [aligned,←sum_div,centered_row,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show (0:ℝ) < 8 by norm_num)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (abs_sum_le_sum_abs _ _) hγ)) (by norm_num)

theorem zz_identity (N : ℕ) : component Z (1:Mat N) = (((N:ℝ)/4:ℝ):ℂ) • 1 := by
  have h (i : Fin N) : (∑ j, ((1:Mat N) i j:ℂ) • (site Z i * site Z j)) =
      ((1/4:ℝ):ℂ) • (1:Op N) := by
    rw [sum_eq_single i]
    · simp [z_axis.site_square]
    · intro j _ hj
      rw [Matrix.one_apply,ite_eq_right (Ne.symm hj),Complex.ofReal_zero]
      module
    simp
  simp only [component,h,sum_const,card_univ,Fintype.card_fin]
  apply ContinuousLinearMap.ext
  intro v
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_apply,smul_apply,smul_apply]
  push_cast
  module

theorem centered_energy (hn : 0 < N) (W : Mat N) (γ : ℝ) :
    component Z W = (2:ℂ) • component Z (centered W γ) +
      ((γ/N:ℝ):ℂ) • (jz N)^2 - ((γ/4:ℝ):ℂ) • (1:Op N) := by
  have hn' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [centered,sub_eq_add_neg,component_scale,component_add,component_neg,
    zz_identity,component_uniform,←z_halfSpin,smul_add,smul_neg,smul_smul]
  push_cast
  rw [show (2:ℂ)*(1/2*((γ:ℂ)/N) * (N/4)) = γ/4 by field_simp]
  simp only [div_eq_mul_inv]
  module

end Angular
end Squeezing.WeakAxis
