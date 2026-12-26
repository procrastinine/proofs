import Kpz.ThermalPressure.LazyPair
import Kpz.ThermalPressure.JointWindow

/-!
# Cut norms and half-line bounds imply the thermal increment estimates
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Joint.RowFamily Real Kpz.Profile Kpz.Profile.Cut
open Scatter.Cell RowSum Jet.Strip
open Kpz.ThermalState.Fusion

variable {b : ℕ} {e : G.form.H} {F : RowFamily G.equilibrium e b}
  {Y : RowIndex b → ℂ → G.form.H} {L M U C r : ℝ}


/-- In the cutoff argument all required continuity estimates are
Hilbert norm estimates, before passing to momentum. -/
structure LeftRows (G : GibbsLimit η β) {e : G.form.H} (F : RowFamily G.equilibrium e b)
    (Y : RowIndex b → ℂ → G.form.H) (C : ℝ) : Prop where
  large : 1 ≤ C
  single : ∀ i x, WeakCut G (F.b i x) (width i + |x|) C
  size : ∀ i x, ‖F.b i x‖ ≤ C * width i
  adjacent : ∀ i x, ‖F.b i x - F.b (nextRow i) x‖ ≤ allowance C (width i + |x|)
  difference : ∀ i x, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ‖F.b i x - F.b i (x+h)‖ ≤ h * allowance C (width i + |x|)
  paired : ∀ i (x t : ℝ), |t| < 1 → ∃ v,
    Y i x - Y i (edge x (-t/2)) = v - G.equilibrium.T (-1) v ∧
    WeakCut G v (width i + |x|) C ∧ ‖v‖ ≤ allowance C (width i + |x|)

def secantStep (L : ℝ) := (64*L)⁻¹

namespace LeftRows

variable (g : LeftRows G F Y C)

include g

lemma adjacent_cut (i : RowIndex b) (x : ℝ) :
    WeakCut G (F.b i x - F.b (nextRow i) x) (width i+|x|) (4*C) := by
  have hc := g.large
  have hu := scale_large i x
  rw [show 4*C = 2*(2*C) by ring]
  apply WeakCut.sub _ _ (by linarith) hu
  · exact (g.single i x).enlarge hc hu (by nlinarith)
  · apply (g.single (nextRow i) x).enlarge hc (scale_large _ _)
    rw [width_next]
    linarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ C)]

lemma secant_cut (i : RowIndex b) (x : ℝ) {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) :
    WeakCut G (F.b i x - F.b i (x+h)) (width i+|x|) (4*C) := by
  have hc := g.large
  have hu := scale_large i x
  rw [show 4*C = 2*(2*C) by ring]
  apply WeakCut.sub _ _ (by linarith) hu
  · exact (g.single i x).enlarge hc hu (by nlinarith)
  · apply (g.single i (x+h)).enlarge hc (scale_large _ _)
    have ht : width i + |x+h| ≤ 2 * (width i+|x|) := by
      linarith [abs_add_le x h,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ C)]

lemma allowance_control (hU : 1 ≤ U) (hu : U ≤ L) :
    C ≤ allowance C U ∧ allowance C U ≤ allowance (4*C) L := by
  have hc := g.large
  have hp : 0 < U := by linarith
  have hl := Real.log_nonneg hU
  unfold allowance
  refine ⟨le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)), ?_⟩
  have hh := Real.log_le_log hp hu
  gcongr
  linarith

end LeftRows

end HalfLine

end Kpz.ThermalPressure

