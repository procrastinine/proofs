import Kpz.ThermalCells.Physical

/-!
# Normalization of the measured current spectrum

At zero wave number the Ward identity alone would not specify the
current. The characteristic function there is obtained directly as
the thermodynamic limit of the periodic current covariance per site.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)


open MeasureTheory

theorem counted_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L : ℕ => (Q.countedRing hc β v L).autocorrelation β (m*L:ℕ) t)
      atTop (𝓝 (Q.cellCorrelation hc v β t)) := by
  obtain ⟨r,ε,_,hε,he⟩ := Q.compare_currents hc v β
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (max (r * t) 1))] with n hn hv'
  have hm : (n:ℝ) ≤ ((m*n:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n (NeZero.pos m)
  obtain ⟨ht',hn'⟩ := max_le_iff.mp (hv'.trans hm)
  rw [Real.norm_eq_abs]
  have hb := hn t ht ht'
  exact hb.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hb) hn')

theorem current_transform (t : ℝ) :
    (Q.physicalCharge hc v β hv).correlation.χ *
      (charFun ((Q.physicalCharge hc v β hv).spectrum.symm.I 0) t).re =
      Q.cellCorrelation hc v β t := by
  let A := Q.physicalCharge hc v β hv
  rw [Q.physical_current hc v β hv]
  change A.correlation.χ * (charFun (symmetrize A.spectrum.I 0) t).re = _
  rw [charFun_symmetrize,neg_zero,Complex.add_conj,A.spectral_current]
  simp only [Complex.div_ofReal_re,Complex.div_ofNat_re,Complex.ofReal_re]
  field_simp [A.correlation.χ_pos.ne']
  rfl

theorem counted_spectrum {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L : ℕ => (Q.countedRing hc β v L).autocorrelation β (m*L:ℕ) t)
      atTop (𝓝 ((Q.physicalCharge hc v β hv).correlation.χ *
        (charFun ((Q.physicalCharge hc v β hv).spectrum.symm.I 0) t).re)) := by
  rw [current_transform hc v β hv]
  exact counted_limit hc v β ht

end Kpz.Yangian.RationalSquare
