module

public import Quench.Three.Dilation.Sharp
public import Quench.Three.Dilation.First

/-!
# The large-circumference side of the exponential envelope

Keep a block of the reference side length on a larger torus.
Its leading vacuum contribution recovers a power of the ratio of
the circumferences. This compensates for the magnetic power when
one shortens the larger square back to the reference length.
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

theorem Realization.primary [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    {w : Weights} (h : Realization v S f w) :
    0 < w (origin,⟨2,0,0⟩) :=
  h.weights.magnetic h.centered h.unit h.large h.basis

theorem block_mass (hf : ∑ a, f a = 0) (hv : spinVariance f = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N M : ι → ℕ} [∀ i, NeZero (M i)]
      {S : ∀ i, RowSpectrum Colour (M i)} {w : Weights} {p : ℝ},
      Realization v S f w → Ratio v N M (1/p) → 1 ≤ p → (∀ᶠ i in v, N i ≤ M i) →
      ∀ᶠ i in v, c * p^η₀ * ceiling f γ₀ (M i) ≤
        moment normalization f (M i) (M i) (N i) := by
  obtain ⟨c,hc,h⟩ := magnetic_weight hf hv
  have h₀ := lowScale_pos
  refine ⟨lowScale/32*c,by positivity,?_⟩
  intro ι v N M hn S w p hw hr hp hN
  obtain ⟨W,rfl,hW⟩ := hw.control
  obtain ⟨a,_,ha⟩ := hW.profile (by norm_num) (by norm_num)
  have h₁ := hw.primary
  have h₂ := ge_of_tendsto (hw.weights (origin,⟨2,0,0⟩))
    ((hw.large.eventually h).mono fun i hi => hi (S i) (hw.basis i))
  rw [hW.primary ha] at h₁ h₂
  have hp' := one_pos.trans_le hp
  have hs := hW.block_lower hw.weights ha h₁ (.of_forall hw.positive) hw.large hr
    ⟨by positivity,(div_le_one hp').mpr hp⟩
  rw [one_div,Real.inv_rpow hp'.le,Real.rpow_neg hp'.le,inv_inv] at hs
  filter_upwards [hs,hN,hw.large.eventually growth_ge,hw.large.eventually square_gap]
    with i hi hi' hg he
  refine le_trans ?_ (hi.trans (vacuumBlock_le _ (hw.basis i) f hi' le_rfl ?_))
  · have := hw.positive i
    gcongr
  intro j hj
  rw [(S i).base_growth calibrated,(he _).equal j hj,one_mul]
  exact hg

theorem broader (hf : ∑ a, f a = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N M : ι → ℕ} [∀ i, NeZero (M i)]
      {S : ∀ i, RowSpectrum Colour (M i)} {w : Weights} {r : ℝ},
      Realization v S f w → Tendsto N v atTop → Ratio v M N (exp r) →
      (∀ᶠ i in v, N i ≤ M i) →
      ∀ᶠ i in v, (exp r)^η₀ * ceiling f γ₀ (M i) ≤
        C * weight r * ceiling f γ₀ (N i) := by
  obtain ⟨c,hc,h⟩ := block_mass hf hv
  obtain ⟨B,hB,hb⟩ := power (ζ := ζ₀) (spin_reference hf hv).decay_exp
  refine ⟨B*2^ζ₀/c,by positivity,?_⟩
  intro ι v N M hn S w r hw hN hr hm
  have hp := exp_pos r
  have hp' : 1 ≤ exp r := by
    refine ge_of_tendsto (show Tendsto _ _ _ from hr) ?_
    filter_upwards [hm,hN.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact (one_le_div (by positivity : (0:ℝ) < N i)).mpr (by exact_mod_cast hi)
  have hs := h hw ((ratio_self hN).scale hr hp hN) hp' hm
  have h₁ : (exp r)^ζ₀ ≤ weight r := by
    rw [← Real.exp_mul,mul_comm r]
    exact le_add_of_nonneg_left (exp_pos _).le
  filter_upwards [hs,hm,hN.eventually (eventually_gt_atTop 0),
    Tendsto.eventually hr (gt_mem_nhds (show exp r < 2*exp r by linarith))]
    with i hi hi' h₀ h₂
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc,← mul_assoc]
  refine (hi.trans (hb f _ _ h₀ hi')).trans ?_
  have ht : (2*exp r)^ζ₀ = 2^ζ₀ * (exp r)^ζ₀ := Real.mul_rpow (by norm_num) hp.le
  have h₃ : ((M i:ℝ)/N i)^ζ₀ ≤ 2^ζ₀ * weight r :=
    (rpow_le_rpow (by positivity) h₂.le (by norm_num)).trans
      (ht.le.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hB.le) (mean_le_ceiling f γ₀ h₀)
    (meanSpin_nonneg calibrated _ _)
    (mul_nonneg hB.le (mul_nonneg (by positivity) (weight_pos _).le))).trans_eq ?_
  field_simp

end Quench.Potts.Three.Magnetic.Dilation
