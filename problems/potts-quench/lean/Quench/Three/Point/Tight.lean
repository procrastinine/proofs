module

public import Quench.Three.Short.Contact
public import Quench.Three.Response.Grid
public import Quench.Kubo.WaveGrid

/-!
# No escape of magnetic weight to high momenta
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Thermal MeasureTheory Real Spectral
open scoped Classical
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {r κ T : ℝ} {L J : ℕ → ℕ} {β Y U : ℕ → ℝ}

def spotModes (β T r : ℝ) (f : Colour → ℝ) (L : ℕ) :=
  Kubo.slice β T r f L (L/(velocity ell * β)) (susceptibilityScale β f)

theorem ShortSquare.spot_tight (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : FK.spinVariance f = 1) (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ i in atTop, ∀ T r : ℝ,
      (∫ κ in (Set.Icc (-R) R)ᶜ, |spotModes (β i) T r f (L i) κ|) ≤ ε := by
  obtain ⟨δ,hδ,hh⟩ := h.contact hf hv (ring_length hβ)
    (fun i => reference_orthonormal (β i)) (ring_close hβ) (ring_aspect hβ hl)
      (bulkEnergy Colour) (show 0 < ε/4 by positivity)
  refine ⟨(δ/2)⁻¹+1,?_⟩
  filter_upwards [hh,hβ.eventually (eventually_gt_atTop 0),ring_nonzero hβ hl,ring_close hβ,
    hl.eventually (eventually_ge_atTop 1),hl.eventually (eventually_gt_atTop (δ/2)),
    scale_pos hf hv hβ] with i hi h₁ hn h₂ h₃ h₄ ha
  let : NeZero (L i) := ⟨hn.ne'⟩
  have hp := mul_pos speed_pos h₁
  have hx := NeZero.pos (thermalRing (β i))
  have hu : velocity ell * β i ≤ 2*thermalRing (β i) := by
    have hs : 1 ≤ (thermalRing (β i):ℝ) := by exact_mod_cast hx
    linarith [(abs_le.mp h₂).2]
  intro T r
  rw [show ε = 2*(ε/2) by ring]
  refine Kubo.slice_tail h₁ hf hp ha (half_pos hδ) h₃ ((lt_div_iff₀ hp).mp h₄) ?_ T r
  intro d hd
  have hd' : (d:ℝ) ≤ δ*thermalRing (β i) := by
    linarith [mul_le_mul_of_nonneg_left hu hδ.le]
  specialize hi d hd'
  rw [mul_div_assoc,abs_mul,abs_of_pos hp]
  rw [mul_div_assoc,abs_mul,abs_of_pos (by positivity : 0 < (thermalRing (β i):ℝ))] at hi
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (by linarith)

theorem spot_local (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hβ : Tendsto β atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * β i)) atTop atTop)
    (hy : Tendsto Y atTop (𝓝 r)) (hu : Tendsto U atTop (𝓝 T)) :
    LocallyUniform (fun i => spotModes (β i) (U i) (Y i) f (L i))
      (fun κ => cos (r*κ) * profile x₀ (κ,T)) := by
  have hc : Continuous (fun κ => cos (r*κ) * profile x₀ (κ,T)) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((profile_continuous (by norm_num) (by norm_num)).comp
        (continuous_id.prodMk continuous_const))
  rw [locallyUniform_iff hc]
  intro K a hk
  have hm := joint_scale hf hv hβ hl (momentumGrid_limit hl hk)
    (by
      filter_upwards [ring_nonzero hβ hl] with i hi
      exact ⟨_,div_mul_cancel₀ _ (by positivity)⟩) hu
  refine (((continuous_cos.tendsto _).comp (hy.mul (Kubo.step_tendsto hl hk))).mul hm).congr' ?_
  filter_upwards [Kubo.eventually_included (hβ.const_mul_atTop speed_pos) hl hk] with i hi
  rw [spotModes,Kubo.slice,Kubo.cells,ite_eq_left hi,Kubo.weightedMode,mul_div_assoc (cos _)]
  rfl

end Quench.Potts.Three.Magnetic
end
