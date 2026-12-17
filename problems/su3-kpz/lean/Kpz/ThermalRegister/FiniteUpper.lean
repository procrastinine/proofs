import Kpz.ThermalRegister.CutLocalWaves
import Kpz.ThermalTransport.FiniteWaves
import Kpz.ThermalFlow.SpinUpper

/-!
# A finite-wave criterion for thermal superdiffusion

At each target exponent one family of physical cuts suffices.
The waves only involve the imaginary-time averaged current. The result
is a bound for the spectral measure of the actual current, with the
static susceptibility normalization and at every momentum.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

variable {G} {q : One d}

/-- The same argument works with any representative of the current
whose difference has a primitive with bounded finite waves. -/
theorem spinUpper_of_finite {z y : G.form.H}
    (h : ∀ a : ℕ, 1 ≤ a → G.FiniteWaves q z a a)
    (hy : Singlet.IsGen G.form.U y (z-G.form.embed (spinCurrent η q)))
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ k W, ‖G.equilibrium.packet k W y‖ ≤ A) :
    G.SpinUpper q := by
  intro hc hp
  obtain ⟨C,hC,hl⟩ := G.current_cone q
  exact WaveScales.upper fun a ha =>
    (h a ha).bounds hc hp hy hA hb hC (by norm_num) (by norm_num) hl

theorem averaged_spinUpper
    (h : ∀ a : ℕ, 1 ≤ a → G.FiniteWaves q (G.averagedCurrent q) a a) :
    G.SpinUpper q := by
  obtain ⟨A,hA,hb⟩ := G.primitive_packets q
  exact spinUpper_of_finite h (G.current_primitive q) hA hb

end Kpz.ThermalTransport.GibbsLimit
