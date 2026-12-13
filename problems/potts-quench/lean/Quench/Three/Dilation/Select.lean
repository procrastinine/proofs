module

public import Quench.Three.Dilation.Scale

/-!
# Simultaneous choices of spin tables

The same ultrafilter may be used at every positive aspect ratio.
To compare different circumferences we record both the normalized
spin table at a single size and the factor converting it to a
common reference normalization.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

variable [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)} {w : Weights} {a : ℝ}

theorem scale_exists (hf : ∑ a, f a = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N v atTop) (hr : Ratio v M N (exp r)) (ho : ∀ i, (S i).Orthonormal) :
    ∃ w a, Scale v N S f r w a := by
  have h := spin_reference hf hv
  have hm := ratio_large hn hr (exp_pos _)
  obtain ⟨w,hw⟩ := h.compact one_pos one_pos hm
    (.of_forall fun i => by simp) (.of_forall fun i => by simp) ho
  have ht : Realization v S f w := ⟨hf,hv,hm,ho,hw⟩
  obtain ⟨C,_,hc⟩ := uniform_scale hf hv
  let g (i : ι) := ceiling f γ₀ (M i) / ceiling f γ₀ (N i)
  have hg : (↑(v.map g) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (C*weight r / (exp r)^η₀)) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    filter_upwards [hn.eventually (eventually_gt_atTop 0),hc ht hn hr] with i hi hi'
    exact ⟨div_nonneg (ht.positive _).le (ceiling_pos hf hv _ hi).le,
      (le_div_iff₀ (by positivity : (0:ℝ) < (exp r)^η₀)).mpr ((mul_comm _ _).le.trans hi')⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hg
  rw [Ultrafilter.coe_map] at ha
  exact ⟨w,a,ht,hn,hr,ha⟩

theorem scale_envelope (hf : ∑ a, f a = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N M : ι → ℕ} [∀ i, NeZero (M i)]
      {S : ∀ i, RowSpectrum Colour (M i)} {w : Weights} {r a}, Scale v N S f r w a →
      (exp r)^η₀ * a ≤ C * weight r := by
  obtain ⟨C,hC,h⟩ := uniform_scale hf hv
  refine ⟨C,hC,?_⟩
  intro ι v N M hn S w r a hs
  exact le_of_tendsto (hs.factor.const_mul _) (h hs.toRealization hs.reference hs.aspect)

namespace Scale

variable (h : Scale v N S f r w a)
include h

theorem nonnegative : 0 ≤ a := by
  refine ge_of_tendsto h.factor ?_
  filter_upwards [h.reference.eventually (eventually_gt_atTop 0)] with i hi
  exact div_nonneg (h.positive i).le (ceiling_pos h.centered h.unit _ hi).le

theorem mass_limit : Tendsto (fun i => magneticMass (S i) f / ceiling f γ₀ (N i)) v
    (𝓝 (a*w (origin,⟨2,0,0⟩))) := by
  refine (h.factor.mul (h.weights (origin,⟨2,0,0⟩))).congr fun i => ?_
  change ceiling f γ₀ (M i) / ceiling f γ₀ (N i) *
    (magneticMass (S i) f / ceiling f γ₀ (M i)) = _
  rw [mul_comm,div_mul_div_cancel₀ (h.positive i).ne']

theorem unit_factor (he : M = N) : a = 1 := by
  refine tendsto_nhds_unique h.factor (tendsto_const_nhds.congr fun i => ?_)
  rw [← he,div_self (h.positive i).ne']

end Scale

theorem select_scale (hf : ∑ a, f a = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N v atTop) (r : ℝ) :
    ∃ M : ι → ℕ, ∃ _ : ∀ i, NeZero (M i), ∃ S : ∀ i, RowSpectrum Colour (M i),
      ∃ w a, Scale v N S f r w a := by
  obtain ⟨L,hL,hL'⟩ := always_positive (Contact.width_large hn (exp_pos r))
  let := hL
  have hr := ratio_congr (Contact.width_ratio hn (exp_pos r)) hL'
  obtain ⟨T,hT⟩ := select_rows L
  exact ⟨L,hL,T,scale_exists hf hv hn hr hT⟩

end Quench.Potts.Three.Magnetic.Dilation
