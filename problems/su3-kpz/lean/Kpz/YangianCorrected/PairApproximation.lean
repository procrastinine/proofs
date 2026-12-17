import Kpz.YangianCorrected.PairSmooth

/-!
# Arbitrary-order interchange on a short physical interval

The error decays as a power of the smaller register width. Its constant
depends on the physical spin bound and the common coefficient estimate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


open Doublet

variable {U : ℂ → PairM (SymIdx 2 s) α} {V : ℂ → PairM (SymIdx 2 t) α}
    {D K : ℝ} {p k : ℕ} {Q : Cartesian (Mat α)} {z : ℂ}

def interchangeCost (D K : ℝ) := (4*Real.exp (4*K)+1)*growth D ^ 2

theorem approximate_interchange [Nonempty α]
    (hm : Solution (Cartesian.basis Q) j M) (hc : Compact (Cartesian.basis Q) j)
    (hq : ∀ i, (Q i)ᴴ = Q i) (hb : ∑ i, ‖Q i‖ ≤ K)
    (hu : Approximation M k s D U) (hv : Approximation M k t D V)
    (hs : 2*t ≤ s) (ht : 2 ≤ t) (hk : p+2 ≤ k) (hz : ‖z‖ ≤ 1/8) :
    ‖Doublet.defect (panel α s t) ((s:ℝ)-t) (inOrder U V) (reversed U V) z‖ ≤
      interchangeCost D K / (t:ℝ)^p := by
  have hd : t < s := by omega
  have hv' : (t:ℝ) ≤ (s:ℝ)-t := le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : t+t ≤ s))
  obtain ⟨hx,hy⟩ := products_smooth hu hv
  obtain ⟨h₁,h₂⟩ := products_jet hu hv hd.le hk
  have hw := Jet.interchange (sub_pos.mpr (by exact_mod_cast hd)) hv' (by omega)
    (total_bound α hs ht) (full_right α hd.le) (full_left α hd.le)
    (panel_equivariant hd.le Q) (norm_panel α hd.le) hx hy
    (fun _ h => invariant_product hm hq hu hv (by linarith)) (sq_nonneg _)
    (products_bounded hu hv) h₁ h₂ (formal_interchange hm hc hd (by omega)) hz
  have he : ∑ i, ‖totalPhys s t Q i‖ ≤ K :=
    (sum_le_sum fun i _ => norm_site (Q i)).trans hb
  refine hw.trans ?_
  unfold interchangeCost
  gcongr

end Kpz.Yangian.Corrected.Symmetric.Pair

