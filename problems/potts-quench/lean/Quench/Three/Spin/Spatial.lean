module

public import Quench.Three.Point.Uniform
public import Quench.Kubo.SpinSymmetry

/-!
# A uniform response estimate for all spin preparations

Both the colour direction and the spatial support of the preparation
can vary across the chain. The error depends on the sum of absolute
projections onto the detector direction. Components orthogonal to it
make no contribution even at finite volume.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Thermal MeasureTheory Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {r κ T : ℝ} {L J : ℕ → ℕ} {β Y U : ℕ → ℝ}

theorem spatial_uniform (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f : Colour → ℝ, ∑ a, f a = 0 → FK.spinVariance f = 1 →
      ∀ g : Fin (L i) → Colour → ℝ,
      |velocity ell * β i / (2*π) *
        deriv (Kubo.spatial (β i) (β i*U i/(2*π)) f (L i) g) 0 /
          deriv (Kubo.release (β i) 0 0 f (L i)) 0 -
        ∑ d, Kubo.spinDot f (g d) * pointProfile x₀ (Kubo.siteCoord (velocity ell*β i) d,T)| ≤
        ε * ∑ d, |Kubo.spinDot f (g d)| := by
  filter_upwards [ring_nonzero hβ hl,spot_uniform standard_centred standard_unit hβ hl hu hε]
    with i hn hi
  let : NeZero (L i) := ⟨hn.ne'⟩
  intro f hf hv g
  refine Kubo.spatial_estimate hf hv ?_ g
  intro j
  rw [Kubo.unit_mode hf hv standard_centred standard_unit,
    Kubo.unit_localized hf hv standard_centred standard_unit _ _ j]
  exact hi j

theorem average_limit {s a b m : ℕ → ℝ} {M B : ℝ}
    (hs : ∀ᶠ i in atTop, 0 < s i)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |s i * a i - b i| ≤ ε * m i)
    (hm : Tendsto (fun i => (s i)⁻¹ * m i) atTop (𝓝 M))
    (hb : Tendsto (fun i => (s i)⁻¹ * b i) atTop (𝓝 B)) :
    Tendsto a atTop (𝓝 B) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2*(|M|+1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hs,he δ hd,hm.eventually (gt_mem_nhds
    (show M < |M|+1 by linarith [le_abs_self M])),
    Metric.tendsto_nhds.mp hb (ε/2) (half_pos hε)] with i hi h₁ h₂ h₃
  have hh : |a i-(s i)⁻¹*b i| ≤ ε/2 := by
    rw [show a i-(s i)⁻¹*b i = (s i)⁻¹*(s i*a i-b i) by field_simp,abs_mul,
      abs_of_pos (inv_pos.mpr hi)]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (s i)⁻¹)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₂.le hd.le).trans_eq (by unfold δ; field_simp)
  rw [Real.dist_eq] at h₃ ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith : |a i-(s i)⁻¹*b i| + |(s i)⁻¹*b i-B| < ε)

theorem spatial_limit {F : ℕ → Colour → ℝ} {g : ∀ i, Fin (L i) → Colour → ℝ}
    (hf : ∀ i, ∑ a, F i a = 0) (hv : ∀ i, FK.spinVariance (F i) = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) {M B : ℝ}
    (hm : Tendsto (fun i => (velocity ell * β i / (2*π))⁻¹ *
      ∑ d, |Kubo.spinDot (F i) (g i d)|) atTop (𝓝 M))
    (hb : Tendsto (fun i => (velocity ell * β i / (2*π))⁻¹ *
      ∑ d, Kubo.spinDot (F i) (g i d) * pointProfile x₀ (Kubo.siteCoord (velocity ell*β i) d,T))
        atTop (𝓝 B)) :
    Tendsto (fun i =>
      deriv (Kubo.spatial (β i) (β i*U i/(2*π)) (F i) (L i) (g i)) 0 /
        deriv (Kubo.release (β i) 0 0 (F i) (L i)) 0) atTop (𝓝 B) := by
  refine average_limit ?_ ?_ hm hb
  · filter_upwards [hβ.eventually (eventually_gt_atTop 0)] with i hi
    exact div_pos (mul_pos speed_pos hi) (by positivity)
  intro ε hε
  filter_upwards [spatial_uniform hβ hl hu hε] with i hh
  rw [← mul_div_assoc]
  exact hh (F i) (hf i) (hv i) (g i)

end Quench.Potts.Three.Magnetic
end
