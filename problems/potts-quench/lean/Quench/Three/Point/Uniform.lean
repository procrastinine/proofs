module

public import Quench.Three.Point.Scaling
public import Quench.Thermal.PointCorrection
public import Quench.Kubo.CellReconstruction

/-!
# A single error bound valid at all lattice sites

The mode response converges in integral norm. Fourier inversion of a
step function differs from inversion at the lattice points by an
explicit sinc factor. Keeping this factor permits uniform control
all the way to the opposite side of the ring.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Thermal MeasureTheory Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {r κ T : ℝ} {L J : ℕ → ℕ} {β Y U : ℕ → ℝ}

theorem spot_norm (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) :
    Integrable (fun κ => profile x₀ (κ,T)) ∧
    Tendsto (fun i => ∫ κ, |spotModes (β i) (U i) 0 f (L i) κ - profile x₀ (κ,T)|)
      atTop (𝓝 0) := by
  have h := spot_local hf hv hβ hl (tendsto_const_nhds (x := 0)) hu
  simp only [zero_mul,cos_zero,one_mul] at h
  refine h.norm_limit ?_ ?_ ?_ ?_
  · exact (profile_continuous (by norm_num) (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  · exact fun _ => (Kubo.slice_measurable _ _ _ _ _ _ _).aestronglyMeasurable
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    exact Kubo.slice_integrable hi _ _ _ _ _ _
  · intro ε hε
    obtain ⟨R,hr⟩ := (short_square hf hv).spot_tight hf hv hβ hl hε
    exact ⟨R,hr.mono fun i hi => hi (U i) 0⟩

theorem spot_uniform_scale (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ d : Fin (L i),
      |velocity ell * β i / (2*π) *
        deriv (Kubo.localized (β i) (β i*U i/(2*π)) f f (L i) d.val) 0 /
          susceptibilityScale (β i) f - pointProfile x₀ (Kubo.siteCoord (velocity ell*β i) d,T)| ≤
        ε := by
  obtain ⟨hi,h⟩ := spot_norm hf hv hβ hl hu
  have he := (h.add (hl.inv_tendsto_atTop.const_mul π)).div_const 4
  rw [mul_zero,add_zero,zero_div] at he
  filter_upwards [ring_nonzero hβ hl,hβ.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0),he.eventually (gt_mem_nhds hε)] with i hn h₁ h₂ h₃
  let : NeZero (L i) := ⟨hn.ne'⟩
  intro d
  have hp := mul_pos speed_pos h₁
  exact (point_error (by norm_num) (by norm_num) hi (Kubo.slice_integrable h₂ _ _ _ _ _ _)
    h₂ (Kubo.siteCoord_bound hp d) (Kubo.site_slice hp _ _ _ _ d)).trans h₃.le

theorem rescale_error {x y u B ε : ℝ} (hB : 0 < B) (hy : |y| ≤ B)
    (hu : 1/2 ≤ u) (hx : |x-y| ≤ ε/4)
    (he : |u-1| ≤ ε/(4*B)) (hε : 0 < ε) :
    |x/u-y| ≤ ε := by
  have hp : 0 < u := by linarith
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh : |y*(u-1)| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hy he (abs_nonneg _) hB.le).trans_eq (by field_simp)
  have h₀ := (abs_sub _ _).trans (add_le_add hx hh)
  have h₁ : x-y-y*(u-1) = x-u*y := by ring
  rw [h₁] at h₀
  linarith [mul_le_mul_of_nonneg_left hu hε.le]

theorem spot_uniform (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hu : Tendsto U atTop (𝓝 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ d : Fin (L i),
      |velocity ell * β i / (2*π) *
        deriv (Kubo.localized (β i) (β i*U i/(2*π)) f f (L i) d.val) 0 /
          deriv (Kubo.release (β i) 0 0 f (L i)) 0 -
            pointProfile x₀ (Kubo.siteCoord (velocity ell*β i) d,T)| ≤ ε := by
  have hB := point_pos (by norm_num : 0 < x₀) (by norm_num) (0,0)
  have h := finite_static hf hv hβ hl
  filter_upwards [spot_uniform_scale hf hv hβ hl hu (show 0 < ε/4 by positivity),
    h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    Metric.tendsto_nhds.mp h _ (show 0 < ε/(4*pointProfile x₀ (0,0)) by positivity),
    scale_pos hf hv hβ] with i h₁ h₂ h₃ ha
  intro d
  rw [Real.dist_eq] at h₃
  have hh := rescale_error hB (point_bound (by norm_num) (by norm_num) _ _)
    h₂.le (h₁ d) h₃.le hε
  rw [div_div_div_cancel_right₀ ha.ne'] at hh
  exact hh

end Quench.Potts.Three.Magnetic
end
