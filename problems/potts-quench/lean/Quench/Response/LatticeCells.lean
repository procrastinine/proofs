module

public import Quench.Response.LatticeSamples
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Sums over sites as ordinary integrals

Use left endpoints of the lattice cells of width 1/n. The identity is
exact for real scales n>0. Their countable partition also permits use
of dominated convergence with a single integrable envelope.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Quench

def site (n r : ℝ) : ℤ := ⌊r*n⌋

def sitePoint (n r : ℝ) : ℝ := (site n r : ℝ)/n

variable {n r : ℝ}

theorem site_measurable (n : ℝ) : Measurable (site n) :=
  (measurable_id.mul measurable_const).floor

theorem sitePoint_measurable (n : ℝ) : Measurable (sitePoint n) := by
  unfold sitePoint
  exact (Measurable.of_discrete.comp (site_measurable n)).div_const _

theorem site_eq (hn : 0 < n) (j : ℤ) (r : ℝ) :
    site n r = j ↔ r ∈ Ico ((j:ℝ)/n) ((j+1)/n) := by
  rw [site,Int.floor_eq_iff,mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn]

theorem sitePoint_le (hn : 0 < n) (r : ℝ) : sitePoint n r ≤ r :=
  ((site_eq hn (site n r) r).mp rfl).1

theorem lt_sitePoint (hn : 0 < n) (r : ℝ) : r < sitePoint n r + n⁻¹ := by
  simpa only [sitePoint,add_div,one_div] using ((site_eq hn (site n r) r).mp rfl).2

theorem sitePoint_tendsto {N : ℕ → ℝ} (h : Tendsto N atTop atTop) (r : ℝ) :
    Tendsto (fun i => sitePoint (N i) r) atTop (𝓝 r) := by
  have hp := h.eventually (eventually_gt_atTop 0)
  have hl : Tendsto (fun i => r - (N i)⁻¹) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.sub h.inv_tendsto_atTop (a := r)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hp.mono fun _ hi => by linarith [lt_sitePoint hi r])
    (hp.mono fun _ hi => sitePoint_le hi r)

theorem abs_le_sitePoint (hn : 0 < n) (r : ℝ) : |r| ≤ |sitePoint n r| + n⁻¹ := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
    exact (lt_sitePoint hn r).le.trans (add_le_add_left (le_abs_self _) _)
  · rw [abs_of_nonpos h]
    exact (neg_le_neg (sitePoint_le hn _)).trans ((neg_le_abs _).trans
      (le_add_of_nonneg_right (by positivity)))

theorem integral_sites {𝕜 : Type*} [RCLike 𝕜] {F : ℤ → 𝕜} (hn : 0 < n)
    (hi : Integrable (fun r => F (site n r))) :
    (∫ r, F (site n r)) = (n:𝕜)⁻¹ * ∑' j : ℤ, F j := by
  let s (j : ℤ) := Ico ((j:ℝ)/n) ((j+1)/n)
  have he : ⋃ j, s j = univ := eq_univ_iff_forall.mpr fun r =>
    mem_iUnion.mpr ⟨_,(site_eq hn _ _).mp rfl⟩
  have hm : ∀ j, MeasurableSet (s j) := fun _ => measurableSet_Ico
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    exact disjoint_left.mpr fun r hi hj =>
      hij (((site_eq hn i r).mpr hi).symm.trans ((site_eq hn j r).mpr hj))
  have hh := integral_iUnion hm hd (hi.integrableOn (s := ⋃ j, s j))
  rw [he,setIntegral_univ] at hh
  rw [hh,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hv : volume.real (s j) = n⁻¹ := by
    rw [show s j = _ from rfl,Real.volume_real_Ico,add_div,add_sub_cancel_left,one_div,
      max_eq_left (by positivity)]
  rw [← RCLike.ofReal_inv,← hv,← RCLike.real_smul_eq_coe_mul,← setIntegral_const]
  exact setIntegral_congr_fun (hm _) fun r hr => congrArg F ((site_eq hn j r).mpr hr)

theorem latticeSum_cells (hn : 0 < n) {F : ℝ → ℂ}
    (hi : Integrable (fun r => F (sitePoint n r))) :
    latticeSum n F = ∫ r, F (sitePoint n r) :=
  (integral_sites (F := fun j => F (j/n)) hn hi).symm

end Quench
end
