import Kpz.ThermalDefect.RectangularColour
import Kpz.ThermalPressure.TwoCharges

/-!
# A common colour unit on every rectangular site
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)
open Kpz.ThermalPressure Kpz.ThermalHierarchy Kpz.Profile.Scatter.Cell
open Kpz.Profile.Scatter.RectangleModule

variable {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  (F : PhysicalFamily (square D hS (rank_bound site)) site)
open Kpz.ThermalState Kpz.ThermalPressure Kpz.Yangian.Cells
open Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Yangian.Thermodynamic

variable {q : One d}

include hS in
omit [NeZero d] in
lemma direction (hq : q.IsHermitian) (ht : Matrix.trace q = 0) :
    ∃ v : Fin n → ℝ, (unitScale S.V).act v = q := by
  obtain ⟨v,h⟩ := exists_site_charge hS hq ht
  refine ⟨(Real.sqrt 2)⁻¹ • v,?_⟩
  have hu : (unitScale S.V).act v = (Real.sqrt 2 : ℂ) • S.V.act v := by
    simp only [LaxFamily.Rep.act,unitScale,LaxFamily.Rep.scale,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  have he : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [LaxFamily.Rep.act_smul,hu,Complex.ofReal_inv,inv_smul_smul₀ he,h]

include hS in
omit [NeZero d] in
lemma spin_exists (hq : q.IsHermitian) (ht : Matrix.trace q = 0) (hn : q ≠ 0) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ (unitScale S.V).act v = q := by
  obtain ⟨v,hv⟩ := direction hS hq ht
  refine ⟨v,?_,hv⟩
  intro h
  subst v
  apply hn
  rw [← hv]
  simp [LaxFamily.Rep.act]

variable (v : Fin n → ℝ)

include hS in
lemma lengths (hv : v ≠ 0) :
    0 < (∑ i, (v i)^2) / (d:ℝ) ∧
    ((↑((∑ i, (v i)^2) / (d:ℝ)) : ℂ) * factor d) * n = ((∑ i, (v i)^2 : ℝ) : ℂ) := by
  constructor
  · obtain ⟨i,h⟩ := Function.ne_iff.mp hv
    have he : 0 < (v i)^2 := sq_pos_of_ne_zero h
    exact div_pos (he.trans_le (Finset.single_le_sum (f:=fun j => (v j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  · rw [mul_assoc,factor_rank hS,Complex.ofReal_div,Complex.ofReal_natCast,
      div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne d)]

variable {r : ℕ} [NeZero r]

lemma variance_scale (hv : v ≠ 0) (x : Coeff r) (β : ℝ) :
    endVariance (square D hS (rank_bound site)) v x β =
      ((∑ i, (v i)^2) / (d:ℝ)) *
      (2 * directionValue (affine (square D hS (rank_bound site)) 0 x) (factor d) β) := by
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  rw [endVariance_eq _ _ hu (lengths hS v hv).2]
  unfold directionValue directionEnergy energy Kpz.ThermalPressure.density
  rw [mul_assoc (↑((∑ i, (v i)^2) / (d:ℝ)) : ℂ),Complex.re_ofReal_mul]
  ring

end Kpz.ThermalDefect.Slots.Rectangular
