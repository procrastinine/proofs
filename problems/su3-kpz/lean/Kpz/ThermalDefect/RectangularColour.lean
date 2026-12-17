import Kpz.ThermalDefect.RectangularLaws
import Kpz.ThermalPressure.HierarchyGradient
import Kpz.Profile.ScatterFluctuation
import Kpz.LaxFamily.PermCoherent

/-!
# Normalizing the spin by its defining variance

The defining spin basis has trace length squared one after rescaling.
Thus a colour of squared Euclidean length d has unit variance in the
defining representation. On a rectangle its variance is the ratio of
the two quadratic trace forms.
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

include hS

omit [NeZero d] in
lemma spin_count : 0 < n := by
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast S.two_le
  have hn : (0:ℝ) < n := by rw [hS.card];nlinarith
  exact_mod_cast hn

omit [NeZero d] in
lemma factor_rank : factor d * n = (d:ℂ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast spin_count hS
  rw [factor,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_natCast,
    ← hS.card,div_mul_cancel₀ _ hn.ne']

omit [NeZero d] in
lemma adjoint : (S.𝔤.scale (Real.sqrt 2) (by positivity)).Cadj = 2 * (d:ℝ) := by
  change (Real.sqrt 2)^2 * S.𝔤.Cadj = _
  rw [Real.sq_sqrt (by norm_num),hS.Cadj (spin_count hS)]

abbrev spin := unitScale (D.aux S hS (rank_bound site))

lemma spin_ratio : (ratio d (site.1.val+1) (site.2+1)).re = d * (spin hS D).cT := by
  have hf : (spin hS D).cT = traceFactor d (site.1.val+1) (site.2+1) := by
    change (Real.sqrt 2)^2 * (traceFactor d (site.1.val+1) (site.2+1) / 2) = _
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [hf]
  suffices ratio d (site.1.val+1) (site.2+1) =
      ((d * traceFactor d (site.1.val+1) (site.2+1) : ℝ) : ℂ) by
    rw [this,Complex.ofReal_re]
  unfold ratio area traceFactor
  push_cast
  have hc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  field_simp
  ring

lemma spin_positive : 0 < (spin hS D).cT := by
  have ht := ratio_pos site
  rw [spin_ratio hS D] at ht
  exact pos_of_mul_pos_right ht (by positivity)

omit [NeZero d] in
lemma basis_norm : (unitScale S.V).cT = 1 / (d:ℝ) := by
  change (Real.sqrt 2)^2 * S.V.cT = _
  rw [Real.sq_sqrt (by norm_num),hS.cV ⟨0,spin_count hS⟩]
  ring

omit [NeZero d] in
lemma chi (v : Fin n → ℝ) :
    (ntr ((unitScale S.V).act v * (unitScale S.V).act v)).re =
      (∑ i, (v i)^2) / (d:ℝ) := by
  rw [Kpz.LaxChain.ntr_act_mul_act,basis_norm hS,Complex.ofReal_re]
  ring

lemma action (v : Fin n → ℝ) :
    (spin hS D).act v = D.action ((unitScale S.V).act v) := by
  simp only [spin,unitScale,LaxFamily.Rep.scale,LaxFamily.Rep.act,D.aux_T S hS (rank_bound site),
    map_sum,map_smul]

end Kpz.ThermalDefect.Slots.Rectangular
