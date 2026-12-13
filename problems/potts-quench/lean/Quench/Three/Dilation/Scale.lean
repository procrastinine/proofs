module

public import Quench.Three.Dilation.Broad

/-!
# Compactness for a moving magnetic scale

At a smaller period the comparison follows from the power bound
for the full square mean. At a larger period the block comparison
compensates for the magnetic power. The resulting exponential
envelope works at every positive ratio of lengths.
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

theorem narrower (hf : ∑ a, f a = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N M : ι → ℕ},
      Tendsto N v atTop → ∀ {r : ℝ}, Ratio v M N (exp r) →
      (∀ᶠ i in v, M i ≤ N i) →
      ∀ᶠ i in v, (exp r)^η₀ * ceiling f γ₀ (M i) ≤ C * weight r * ceiling f γ₀ (N i) := by
  obtain ⟨A,hA,h⟩ := all_lengths hf hv
  obtain ⟨B,hB,hb⟩ := all_scales hf hv (r := 1) (by norm_num)
  refine ⟨A*B*2,by positivity,?_⟩
  intro ι v N M hn r hr hm
  have hp := exp_pos r
  have hr' : r ≤ 0 := by
    apply Real.exp_le_one_iff.mp
    refine le_of_tendsto (show Tendsto _ _ _ from hr) ?_
    filter_upwards [hm,hn.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact (div_le_one (by positivity : (0:ℝ) < N i)).mpr (by exact_mod_cast hi)
  have h₀ : (exp r)^η₀ / exp r ≤ weight r := by
    rw [← Real.exp_mul,← Real.exp_sub]
    exact (exp_le_exp.mpr (by linarith : r*η₀-r ≤ -(3/4)*r)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  have hl := (ratio_self hn).scale hr hp hn
  have hu : 1/exp r < 2/exp r := div_lt_div_of_pos_right (by norm_num) hp
  filter_upwards [hm,(ratio_large hn hr hp).eventually (eventually_gt_atTop 0),
    Tendsto.eventually hl (gt_mem_nhds hu)] with i hi hi' h₁
  have h₂ := hb _ _ hi' hi
  rw [Real.rpow_one] at h₂
  have h₃ := mean_le_ceiling f γ₀ (hi'.trans_le hi)
  have h₄ := ceiling_pos hf hv γ₀ (hi'.trans_le hi)
  have h₅ := (h _ hi').trans (mul_le_mul_of_nonneg_left h₂ hA.le)
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (exp r)^η₀)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ A*B*2)) h₄.le)
  rw [show A*B*2*((exp r)^η₀/exp r)*ceiling f γ₀ (N i) =
    (exp r)^η₀*(A*(B*(2/exp r)*ceiling f γ₀ (N i))) by ring]
  have := meanSpin_nonneg calibrated f (N i)
  gcongr

structure Scale (v : Ultrafilter ι) (N : ι → ℕ) {M : ι → ℕ} [∀ i, NeZero (M i)]
    (S : ∀ i, RowSpectrum Colour (M i)) (f : Colour → ℝ) (r : ℝ) (w : Weights) (a : ℝ)
    : Prop extends Realization v S f w where
  reference : Tendsto N v atTop
  aspect : Ratio v M N (exp r)
  factor : Tendsto (fun i => ceiling f γ₀ (M i) / ceiling f γ₀ (N i)) v (𝓝 a)

theorem uniform_scale (hf : ∑ a, f a = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N M : ι → ℕ} [∀ i, NeZero (M i)]
      {S : ∀ i, RowSpectrum Colour (M i)} {w : Weights} {r : ℝ},
      Realization v S f w → Tendsto N v atTop → Ratio v M N (exp r) →
      ∀ᶠ i in v, (exp r)^η₀ * (ceiling f γ₀ (M i) / ceiling f γ₀ (N i)) ≤ C * weight r := by
  obtain ⟨A,hA,h⟩ := broader hf hv
  obtain ⟨B,hB,hb⟩ := narrower hf hv
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  intro ι v N M hn S w r hw hN hr
  have he : ∀ᶠ i in v, (exp r)^η₀ * ceiling f γ₀ (M i) ≤
      max A B * weight r * ceiling f γ₀ (N i) := by
    by_cases hm : ∀ᶠ i in v, N i ≤ M i
    · filter_upwards [h hw hN hr hm,hN.eventually (eventually_gt_atTop 0)] with i hi hi'
      exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (weight_pos _).le) (ceiling_pos hf hv γ₀ hi').le)
    have ha := (not_eventually.mp hm).eventually.mono fun _ hi => (lt_of_not_ge hi).le
    filter_upwards [hb hN hr ha,hN.eventually (eventually_gt_atTop 0)] with i hi hi'
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (weight_pos _).le) (ceiling_pos hf hv γ₀ hi').le)
  filter_upwards [he,hN.eventually (eventually_gt_atTop 0)] with i hi hi'
  rw [← mul_div_assoc,div_le_iff₀ (ceiling_pos hf hv γ₀ hi')]
  exact hi

end Quench.Potts.Three.Magnetic.Dilation
