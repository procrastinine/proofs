import Kpz.Headline.TraceTimed
import Kpz.Headline.TraceScaling
import Kpz.Headline.TraceCharges
import Kpz.Headline.RectangleHeights
import Kpz.Headline.Profile
import Kpz.Profile.SharpPhysical

/-!
# The physical height at unit time

At any spatial offset the limiting height of the swap chain is a
squared distance on the cut. This identifies the physical observable
needed for the two measurements without a differentiability hypothesis
on the momentum process.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference
open Kpz.Profile.Schur.Rectangle Kpz.Profile.Schur.ComplexKernel

variable {B : Static.Family} {d : ℕ} [NeZero d] [NeZero (d-1)]
    {c : ℝ → ℤ → ℝ} {w : ℝ → ℝ}

theorem Static.Family.Timed.height_tendsto (h : B.Timed) (hd : 2 ≤ d)
    (hc : Thermodynamic (B.q d) c) (x : ℝ) :
    Tendsto (fun N => height c N x) atTop (𝓝 ((B.D d).limitNorm x^2)) := by
  have m := B.model d hd
  have hh := m.hermitian
  have hn := m.nonzero
  have ht := m.traceless
  obtain ⟨_,G,_,hG,_,_,_,_,_,_,_,hΓ⟩ := Kpz.Profile.exchange_profile hd hh hn ht
  obtain ⟨a,A,ha,hA,hR⟩ := hG.response_rate hd hh hn ht
  rw [hc.unique (thermodynamic_ct hh)]
  have he := (thermodynamic_ct hh).height_tendsto hd hh hn ht hG.continuous.measurable
    (hG.response_bounds hd hh hn ht) ha hA hR x
  have hl := (hΓ (-x)).2
  simp only [Kpz.Profile.gamma_eq,neg_mul,Real.cos_neg,mul_sub] at hl
  rw [tendsto_nhds_unique hl ((h.unit_time hd x).sub (h.zero_time hd x))] at he
  simpa only [add_sub_cancel] using he

theorem Static.Family.Timed.separation (h : B.Timed) (hd : 10^250 ≤ d)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective B.D measurement) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  have hd' := Static.Family.dimension (Threshold.of_nat hd)
  have m := B.model d hd'
  apply swap_chain_profile.all_from_one hd' m.hermitian m.nonzero m.traceless
  exact measured_separation hd m.hermitian m.nonzero m.traceless (rectangle_heights he hW hw hk)
    (colour_nonneg inner_mem) he both (fun _ hc x _ => h.height_tendsto hd' hc x)

end Kpz.Headline
