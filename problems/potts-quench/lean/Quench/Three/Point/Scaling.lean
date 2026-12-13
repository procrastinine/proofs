module

public import Quench.Three.Point.Tight
public import Quench.Three.Spin.Exponential
public import Quench.Thermal.TightIntegral
public import Quench.Thermal.PointInverse

/-!
# Microscopic response to a single-site spin field

The physical derivative is taken before the joint limit. The amplitude
can be fixed by a vacuum matrix element, by the line susceptibility
or by the initial uniform derivative on the same finite ring.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Thermal MeasureTheory Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {r κ T : ℝ} {L J : ℕ → ℕ} {β Y U : ℕ → ℝ}

theorem spot_integral (hf : ∑ i, f i = 0)
    (hv : FK.spinVariance f = 1) (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hy : Tendsto Y atTop (𝓝 r)) (hu : Tendsto U atTop (𝓝 T)) :
    Integrable (fun κ => cos (r*κ)*profile x₀ (κ,T)) ∧
    Tendsto (fun i => ∫ κ, spotModes (β i) (U i) (Y i) f (L i) κ)
      atTop (𝓝 (∫ κ, cos (r*κ)*profile x₀ (κ,T))) := by
  refine (spot_local hf hv hβ hl hy hu).integral_limit ?_ ?_ ?_ ?_
  · exact (continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((profile_continuous (by norm_num) (by norm_num)).comp
        (continuous_id.prodMk continuous_const))
  · exact fun _ => (Kubo.slice_measurable _ _ _ _ _ _ _).aestronglyMeasurable
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    exact Kubo.slice_integrable hi _ _ _ _ _ _
  · intro ε hε
    obtain ⟨R,hr⟩ := (short_square hf hv).spot_tight hf hv hβ hl hε
    exact ⟨R,hr.mono fun i hi => hi (U i) (Y i)⟩

theorem spot_scale (hf : ∑ i, f i = 0)
    (hv : FK.spinVariance f = 1) (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hj : Tendsto (fun i => 2*π*J i/(velocity ell * β i)) atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => velocity ell * β i / (2*π) *
      deriv (Kubo.localized (β i) (β i*U i/(2*π)) f f (L i) (J i)) 0 /
        susceptibilityScale (β i) f) atTop (𝓝 (pointProfile x₀ (r,T))) := by
  have h₀ : Integrable (fun κ => profile x₀ (κ,T)) := by
    simpa only [zero_mul,cos_zero,one_mul] using
      (spot_integral hf hv hβ hl (tendsto_const_nhds (x := 0)) hu).1
  have h₁ := (spot_integral hf hv hβ hl hj hu).2.div_const (2*π)
  rw [point_inverse (by norm_num) (by norm_num) h₀,mul_div_cancel_left₀ _ (by positivity)] at h₁
  refine h₁.congr' ?_
  have hh := (hl.const_mul_atTop (show 0 < 2*π by positivity)).eventually
    (eventually_gt_atTop (r+1))
  filter_upwards [ring_nonzero hβ hl,hβ.eventually (eventually_gt_atTop 0),hh,
    hj.eventually (gt_mem_nhds (show r < r+1 by linarith))] with i hn h₁ h₂ h₃
  have hN := mul_pos speed_pos h₁
  have hJ : J i < L i := by
    have he := h₃.trans h₂
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hN,
      mul_lt_mul_iff_right₀ (by positivity : 0 < 2*π)] at he
    exact_mod_cast he
  let : NeZero (L i) := ⟨hn.ne'⟩
  rw [spotModes,Kubo.slice_inverse hN _ _ _ _ ⟨_,hJ⟩]
  dsimp only
  ring

theorem spot_quench (hf : ∑ i, f i = 0)
    (hv : FK.spinVariance f = 1) (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hj : Tendsto (fun i => 2*π*J i/(velocity ell * β i)) atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun i => velocity ell * β i / (2*π) *
      deriv (Kubo.localized (β i) (β i*U i/(2*π)) f f (L i) (J i)) 0 /
        deriv (Kubo.release (β i) 0 0 f (L i)) 0) atTop (𝓝 (pointProfile x₀ (r,T))) :=
  normalized_limit (scale_pos hf hv hβ) (spot_scale hf hv hβ hl hj hu)
    (finite_static hf hv hβ hl)

end Quench.Potts.Three.Magnetic
end
