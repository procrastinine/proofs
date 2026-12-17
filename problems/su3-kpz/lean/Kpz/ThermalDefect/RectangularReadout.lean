import Kpz.ThermalDefect.RectangularTransition

/-!
# Single-row measurements of the end free energy

One family of physical probes gives the source at the physical
site and the equilibrium variance for every direction of the
finite hierarchy. The spin units can be chosen independently of
the rectangle used for the measurement.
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
variable {r : ℕ} [NeZero r]

open Filter Topology

open Kpz.Profile.Cut.Jet

theorem physical_source (hc : Canonical hS D F) :
    ∃ T, SourceModel site T (fun _ _ => 0) ∧
      SiteLaw F.rows (siteSource site T (fun _ _ => 0)) :=
  PhysicalFamily.charts_fusion (charts hS D F hc) (probe_swap hS D F)

theorem convex_end (r : ℕ) [NeZero r] :
    CutPotential (potential (m:=r) site (chain hS D) (factor d)) := by
  obtain ⟨P,hc⟩ := physical_family hS D
  exact rectangular_potential (charts hS D P hc) (probe_swap hS D P) (probe_trace hS D P) r

theorem readout (hc : Canonical hS D F) (v : Fin n → ℝ) (hv : v ≠ 0)
    (hχ : ∑ i, (v i)^2 = (d:ℝ)) (x : Coeff r) (β : ℝ) (i : RowIndex d) :
    Tendsto (fun u : ℝ => (quadratic i u ^ 2 / (variance i:ℂ) *
      Complex.log (ratios (affine (chain hS D) 0 x) F.rows β i u)).re) atTop
      (𝓝 (β^2 / 2 * endVariance (chain hS D) v x β)) ∧
    timeFactor site (chain hS D) (factor d) x β =
      (ratio d (site.1.val+1) (site.2+1)).re * x.val 0 -
        β / d * endVariance (chain hS D) v x β ∧
    deriv (timeFactor site (chain hS D) (factor d) x) 0 =
      -endVariance (chain hS D) v x 0 / d := by
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  have hb : factor d * n = ((∑ i, (v i)^2 : ℝ) : ℂ) := by
    rw [factor_rank hS,hχ,Complex.ofReal_natCast]
  exact ⟨probe_variance (chain hS D) v hu hb (charts hS D F hc)
      (probe_swap hS D F) (probe_trace hS D F) x β i,
    time_from_variance (chain hS D) v hu hb site x β,
    trace_slope (chain hS D) v hu hb site x⟩

theorem normalized_colour {q : One d} (hq : q.IsHermitian) (ht : Matrix.trace q = 0)
    (hχ : (ntr (q * q)).re = 1) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∑ i, (v i)^2 = (d:ℝ) ∧
      (spin hS D).act v = D.action q := by
  have hn : q ≠ 0 := by
    intro hz
    simp [hz,ntr] at hχ
  obtain ⟨v,hv,he⟩ := spin_exists hS hq ht hn
  rw [← he,chi hS,div_eq_one_iff_eq (by exact_mod_cast NeZero.ne d)] at hχ
  exact ⟨v,hv,hχ,by rw [action hS D,he]⟩

end Kpz.ThermalDefect.Slots.Rectangular
