module

public import Quench.Kubo.CellReconstruction
public import Quench.Response.WindowPower

/-!
# Sampling a continuous source on a growing ring

An inverse-square bound suffices for convergence of the absolute
Riemann sums. The coordinate of each site uses the centred integer
representative, so sites on either side of the detector are retained.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

open MeasureTheory

variable {Q ε : ℝ} {F : ℤ → ℝ}

variable {N : ℕ → ℝ} {L : ℕ → ℕ} {g : ℝ → ℝ} {A : ℝ}

theorem cell_decay (hq : 1 ≤ Q) (x : ℝ) :
    softWeight (sitePoint Q x) ≤ 4*softWeight x := by
  have h : (1+|sitePoint Q x|)⁻¹ ≤ 2*(1+|x|)⁻¹ := by
    rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith [abs_le_sitePoint (by linarith : 0 < Q) x,inv_le_one_of_one_le₀ hq,
      abs_nonneg (sitePoint Q x)]
  unfold softWeight
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow]
  norm_num

theorem site_included (hN : Tendsto N atTop atTop)
    (hL : Tendsto (fun i => (L i:ℝ)/N i) atTop atTop) (x : ℝ) :
    ∀ᶠ i in atTop, Spatial.included (L i) (site (N i) x) := by
  have h := (sitePoint_tendsto hN x).abs.const_mul 2
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds (show 2*|x| < 2*|x|+1 by linarith)),
    hL.eventually (eventually_gt_atTop (2*|x|+1))] with i hi h₁ h₂
  have hh := h₁.trans h₂
  rw [sitePoint,abs_div,abs_of_pos hi,← mul_div_assoc,div_lt_div_iff_of_pos_right hi,
    ← Int.cast_abs,← Int.natCast_natAbs] at hh
  exact Spatial.included_of_abs (by exact_mod_cast hh)

theorem site_riemann (hN : Tendsto N atTop atTop)
    (hL : Tendsto (fun i => (L i:ℝ)/N i) atTop atTop)
    (hc : Continuous g) (hA : 0 ≤ A) (hg : ∀ x, |g x| ≤ A*softWeight x) :
    Tendsto (fun i => (N i/(2*π))⁻¹ * ∑ j : Fin (L i), g (siteCoord (N i) j))
      atTop (𝓝 (∫ x, g x)) := by
  let s (i : ℕ) := N i/(2*π)
  let G (i : ℕ) := cells (L i) (s i) (fun k => g (k/s i))
  have hs : Tendsto s atTop atTop := hN.atTop_div_const (by positivity)
  have hr : Tendsto (fun i => (L i:ℝ)/s i) atTop atTop := by
    refine (hL.atTop_mul_const (show 0 < 2*π by positivity)).congr fun i => ?_
    simp only [s,div_div_eq_mul_div,div_mul_eq_mul_div]
  have hi := hs.eventually (eventually_gt_atTop 0)
  have hu : Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (hi.mono fun i h => (cells_integrable h _ _).aestronglyMeasurable)
      ?_ (integrable_softWeight.const_mul (A*4)) (ae_of_all _ fun x => ?_)
    · filter_upwards [hs.eventually (eventually_ge_atTop 1)] with i hi'
      refine ae_of_all _ fun x => ?_
      unfold G cells
      split
      · exact (hg (sitePoint (s i) x)).trans
          ((mul_le_mul_of_nonneg_left (cell_decay hi' x) hA).trans_eq (mul_assoc _ _ _).symm)
      rw [norm_zero]
      exact mul_nonneg (by positivity) (softWeight_pos x).le
    · refine ((hc.tendsto x).comp (sitePoint_tendsto hs x)).congr' ?_
      filter_upwards [site_included hs hr x] with i h
      exact (ite_eq_left h).symm
  refine hu.congr' ?_
  filter_upwards [hi] with i h
  exact cells_integral h _ _

end Quench.Potts.Kubo
end
