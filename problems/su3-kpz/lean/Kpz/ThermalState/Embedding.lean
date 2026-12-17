import Kpz.ThermalState.Interval
import Kpz.Yangian.Tracial

/-!
# Comparison across volumes

An identity factor on the unused sites does not alter a Gibbs
expectation. This allows the boundary estimate in a single volume to
compare observables in two different finite intervals.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable {o m a b t : ℕ} {M β : ℝ}

theorem pad_weight (h : o + m ≤ n) (H : Obs d m) (β : ℝ) :
    padL d 0 n o m (weight H β) = weight (padL d 0 n o m H) β := by
  have hc : Continuous (padStar (d := d) h 0) :=
    (padL d 0 n o m).continuous_of_finiteDimensional
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (padStar h 0) hc
    (β • -H) ((NormedSpace.expSeries_radius_eq_top ℂ (Obs d m)).symm ▸ edist_lt_top _ _)
  rw [padStar_apply, padStar_apply, ← Complex.coe_smul, map_smul, map_neg, Complex.coe_smul] at he
  exact he

theorem pad_gibbs (h : o + m ≤ n) {H : Obs d m} (hh : Hᴴ = H) (A : Obs d m) (β : ℝ) :
    gibbs (padL d 0 n o m H) β (padL d 0 n o m A) = gibbs H β A := by
  have hp : (padL d 0 n o m H)ᴴ = padL d 0 n o m H := by
    change star (padStar h 0 H) = padStar h 0 H
    rw [← map_star, star_eq_conjTranspose, hh]
  rw [gibbs_ntr hp, gibbs_ntr hh, ← pad_weight h, ← padL_mul h, ntr_pad h, ntr_pad h]

theorem pad_bond (η : Bond d) (h : o + (m+1) ≤ n+1) (i : Fin m) :
    padL d 0 (n+1) o (m+1) (η.bondF 0 (m+1) i.val) = η.bondF 0 (n+1) (o+i.val) := by
  rw [Bond.bondF, Bond.bondF, dite_eq_left (by omega), dite_eq_left (by omega),
    sub_zero, sub_zero, Int.toNat_natCast, ← Int.natCast_add, Int.toNat_natCast,
    ← Bond.padL_shift 0 (o:ℤ) (m+1), padL_padL h (by omega)]

theorem pad_energy (η : Bond d) (h : o + (m+1) ≤ n+1) :
    padL d 0 (n+1) o (m+1) (η.HZ 0 (m+1)) =
      bondEnergy η (untilSite univ o (o+(m+1))) := by
  rw [HZ_bonds, map_sum, bondEnergy]
  refine sum_bij (fun i _ => ⟨o+i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [untilSite, fromSite, mem_filter, mem_univ, true_and]
    omega
  · intro i hi j hj he
    simp only [Fin.ext_iff] at he
    omega
  · intro j hj
    simp only [untilSite, fromSite, mem_filter, mem_univ, true_and] at hj
    refine ⟨⟨j.val-o, by omega⟩, mem_univ _, ?_⟩
    simp only [Fin.ext_iff]
    omega
  · intro i hi
    rw [pad_bond η h, Int.natCast_add]

theorem HZ_all (η : Bond d) (n : ℕ) : η.HZ 0 (n+1) = bondEnergy η univ :=
  HZ_bonds η n

theorem compare_intervals (η : Bond d) (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (h : o + (m+1) ≤ n+1) (A : Obs d (m+1)) (X : Obs d (n+1))
    (he : padL d 0 (n+1) o (m+1) A = X)
    (ha : After b X) (ha' : Before a X) (hb : b ≤ n+1)
    (hl : o + 3*t + 2 ≤ b) (hr : a + 3*t + 1 ≤ o+(m+1)) :
    ‖gibbs (η.HZ 0 (m+1)) β A - gibbs (η.HZ 0 (n+1)) β X‖ * B.q^t ≤ 2 * B.change * ‖X‖ := by
  have hh : (η.HZ 0 (m+1))ᴴ = η.HZ 0 (m+1) := by
    rw [HZ_all]
    exact bondEnergy_herm _ _
  rw [← pad_gibbs h hh A β, he, pad_energy η h, HZ_all]
  exact restriction η univ B hβ ha ha' (by omega) h hb hl hr

end Kpz.ThermalState
