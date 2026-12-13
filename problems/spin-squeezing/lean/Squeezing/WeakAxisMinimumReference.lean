module

public import Squeezing.WeakAxisMinimumCriterion

@[expose] public section

/-!
# A uniform scale for the residual transverse noise

On the full time window the square root of the ideal determinant
dominates the time dependence of the operator comparison. This
includes the transition from coherent to dephased behavior.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


def referenceDet (m : ℕ) (s : ℝ) := Mixed.determinant m 1 (s/particles m)

theorem reference_early (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => z k/Real.sqrt (particles (n k))) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 1+z k/scale (n k) ≤ 8*Real.sqrt (referenceDet (n k) (z k)) := by
  have hd : Tendsto (fun k => referenceDet (n k) (z k)/prediction (n k) (z k) 0)
      atTop (𝓝 1) := by
    simpa only [referenceDet,prediction,bending,one_pow,one_mul,add_zero] using
      Diffusive.early_determinant hn hs 1
  have hh := hd.sqrt
  rw [Real.sqrt_one] at hh
  filter_upwards [hh.eventually_const_le (by norm_num : (1:ℝ)/2 < 1)] with k hk
  have hp := prediction_pos (n k) (z k) (le_refl 0)
  rw [Real.sqrt_div' _ hp.le,le_div_iff₀ (Real.sqrt_pos.mpr hp)] at hk
  have ht : 1 ≤ Real.sqrt (prediction (n k) (z k) 0) := by
    rw [←Real.sqrt_one,Real.sqrt_le_sqrt_iff hp.le]
    simpa only [add_zero] using prediction_lower (n k) (z k) 0
  have hu := (div_le_div_of_nonneg_right (le_abs_self _) (scale_positive _).le).trans
    (bending_dominates (n k) (z k)).1
  linear_combination 8*hk + ht + hu

theorem reference_finite (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun k => z k/Real.sqrt (particles (n k))) atTop (𝓝 κ)) :
    ∀ᶠ k in atTop, 1+z k/scale (n k) ≤ 8*Real.sqrt (referenceDet (n k) (z k)) := by
  by_cases hx : κ = 0
  · subst κ
    exact reference_early hn hs
  have hz : ∀ᶠ k in atTop, z k ≠ 0 :=
    (hs.eventually_ne hx).mono fun _ hk => (div_ne_zero_iff.mp hk).1
  have hd := (Diffusive.determinant_limit hn hz hs 1).sqrt.const_mul 8
  have hp := Diffusive.finite_positive one_ne_zero hx
  have hu := ((Real.tendsto_sqrt_atTop.comp (particles_top hn)).inv_tendsto_atTop).add
    (hs.div_atTop (scale_top hn))
  rw [add_zero] at hu
  filter_upwards [hu.eventually_lt hd (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp))] with k hk
  have hm := size_pos (n k)
  rw [Pi.inv_apply,Function.comp_apply,Real.sqrt_div' _ hm.le,
    ←one_div,←mul_div_assoc] at hk
  unfold referenceDet
  apply (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hm)).mp
  rw [add_div,div_right_comm]
  exact hk.le

theorem reference_late (hn : Tendsto n atTop atTop)
    (h₀ : ∀ᶠ k in atTop, 0 ≤ z k) (h₁ : ∀ᶠ k in atTop, z k ≤ horizon (n k))
    (hs : Tendsto (fun k => z k/Real.sqrt (particles (n k))) atTop atTop) :
    ∀ᶠ k in atTop, 1+z k/scale (n k) ≤ 8*Real.sqrt (referenceDet (n k) (z k)) := by
  have hd := (ideal_late hn hs (phase_small hn h₀ h₁)).2.2.sqrt
  have hp : (1:ℝ)/4 < Real.sqrt (1/2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  filter_upwards [hd.eventually_const_le hp,h₁,
    (Real.tendsto_sqrt_atTop.comp (particles_top hn)).eventually (eventually_ge_atTop 1)]
      with k hk hu hv
  have hm := size_pos (n k)
  rw [Real.sqrt_div' _ hm.le,le_div_iff₀ (Real.sqrt_pos.mpr hm)] at hk
  have ht := (div_le_iff₀ (scale_positive (n k))).mpr (by rwa [mul_comm] : z k ≤
    Real.sqrt (particles (n k))*scale (n k))
  unfold referenceDet
  rw [Function.comp_apply] at hv
  linear_combination 8*hk + hv + ht

theorem reference_floor :
    ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s ∧ s ≤ horizon m →
      1+s/scale m ≤ 8*Real.sqrt (referenceDet m s) := by
  apply GraphCost.uniform
  intro φ hφ u hu
  by_contra! hf
  obtain ⟨ψ,hψ,hy⟩ := frequently_iff_seq_forall.mp hf
  have hn := hφ.comp hψ
  have hz : ∀ᶠ k in atTop, 0 ≤ u (ψ k) := Eventually.of_forall fun k => (hu (ψ k)).1
  have hs : ∀ᶠ k in atTop, u (ψ k) ≤ horizon (φ (ψ k)) :=
    Eventually.of_forall fun k => (hu (ψ k)).2
  by_cases hx : Tendsto (fun k => u (ψ k)/Real.sqrt (particles (φ (ψ k)))) atTop atTop
  · obtain ⟨k,hk⟩ := (reference_late (z:=u ∘ ψ) hn hz hs hx).exists
    exact (hy k).not_ge hk
  rw [tendsto_atTop] at hx
  push Not at hx
  obtain ⟨M,hM⟩ := hx
  obtain ⟨θ,hθ,hb⟩ := frequently_iff_seq_forall.mp hM
  have hi : ∀ᶠ k in atTop, |u (ψ (θ k))/Real.sqrt (particles (φ (ψ (θ k))))| ≤ M := by
    filter_upwards [hθ.eventually hz] with k hk
    rw [abs_of_nonneg (by positivity)]
    exact (hb k).le
  have hl : ∀ᶠ k in atTop, 1+u (ψ (θ k))/scale (φ (ψ (θ k))) ≤
      8*Real.sqrt (referenceDet (φ (ψ (θ k))) (u (ψ (θ k)))) := by
    apply compactness hi
    intro ω hω x hx
    exact reference_finite (z:=u ∘ ψ ∘ θ ∘ ω) (hn.comp (hθ.comp hω)) hx
  obtain ⟨k,hk⟩ := hl.exists
  exact (hy (θ k)).not_ge hk

end Minimum
end Squeezing.WeakAxis
