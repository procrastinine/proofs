module

public import Squeezing.PairFrequencyGapped

@[expose] public section

/-!
# Uniform frequency estimates in a growing time window

Once the lower endpoint is sufficiently large, the leading coefficients
of the noise and the duration are accurate at every time through the
square-root scale. The comparison of the two quantities requires no
lower endpoint at all.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

variable {N : ℕ → ℝ} {d : ℕ → ℕ} {γ W r g C ε : ℝ}

theorem integrable_coefficient (hγ : 0 < γ) (hu : γ < 2) :
    IntegrableOn (fun u => (1-Real.cos u)*u^(γ-3)) (Ioi 0) := by
  by_contra hi
  have h := area_pos hγ hu
  rw [area_formula hγ,integral_undef hi,mul_zero] at h
  exact (lt_irrefl _) h

theorem uniform (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r)
    (g C : ℝ) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r)) (he : 0 < ε) :
    ∃ T > 0, ∀ᶠ k in atTop, ∀ t : ℝ, T ≤ t → t ≤ C * Real.sqrt (N k) →
      |D (N k) (d k) γ W g t / t^(2-γ) - coefficient γ W r g| < ε ∧
      |R2 (N k) (d k) γ W t / t^(2-γ) - duration γ W r| < ε := by
  by_contra bad
  simp only [eventually_atTop] at bad
  push Not at bad
  choose n hn t ht hc hf using
    fun k : ℕ => bad ((k:ℝ)+1) (by positivity) k
  have htop := tendsto_atTop_mono (f:=id) (g:=n) hn tendsto_id
  have ht' := tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ))
    (g:=t) (fun k => by linarith [ht k]) tendsto_natCast_atTop_atTop
  obtain ⟨h₁,h₂⟩ := law hγ hu hW hr g (N:=N ∘ n) (d:=d ∘ n) (hN.comp htop) ht'
    (hd.comp htop) (Eventually.of_forall hc)
  obtain ⟨k,hk,hk'⟩ := ((Metric.tendsto_nhds.mp h₁ ε he).and
    (Metric.tendsto_nhds.mp h₂ ε he)).exists
  rw [Real.dist_eq] at hk hk'
  exact (hf k hk).not_gt hk'

theorem uniform_comparison (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r)
    (g : ℝ) (hC : 0 < C) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/N k) atTop (𝓝 r)) :
    ∀ᶠ k in atTop, ∀ t : ℝ, 0 < t → t ≤ C * Real.sqrt (N k) →
      (2-γ)*g^2*(R2 (N k) (d k) γ W t-1) ≤ 32*D (N k) (d k) γ W g t ∧
      D (N k) (d k) γ W g t ≤ 2*g^2*(R2 (N k) (d k) γ W t-1) := by
  have ht : Tendsto (fun k => C*Real.sqrt (N k)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hN).const_mul_atTop hC
  have hs := mesh_small hu hN ht (C:=C) (Eventually.of_forall fun _ => le_rfl)
  have hl := (mesh_limit hγ hW hr hN ht hd hs).1
  filter_upwards [grid_positive hN ht hr hd,hl.eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with k hk hm t ht' hb
  apply comparison hk.1 hk.2.1 hγ hu hW g ht'
  exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hb hW.le) hγ.le) (Nat.cast_nonneg _)).trans hm.le

end Squeezing.PairNoise.Frequency
