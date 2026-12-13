module

public import Squeezing.GraphCostShape

@[expose] public section

/-!
# Lower bounds and the location of the optimum

Within any bounded multiple of the square-root time, a vanishing cost
requires the shear to diverge and remain small compared with √N.
The relative law therefore tests every candidate minimizing sequence.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ} {C : ℝ}

theorem compactness {P : ℕ → Prop} (hb : ∀ᶠ k in atTop, |s k| ≤ C)
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ K : ℝ, Tendsto (s ∘ φ) atTop (𝓝 K) →
      ∀ᶠ k in atTop, P (φ k)) : ∀ᶠ k in atTop, P k := by
  by_contra! hf
  obtain ⟨ψ,hψ,hp⟩ := frequently_iff_seq_forall.mp hf
  have hi : ∀ᶠ k in atTop, (s ∘ ψ) k ∈ Set.Icc (-C) C :=
    (hψ.eventually hb).mono fun _ hk => abs_le.mp hk
  obtain ⟨K,_,φ,hφ,hK⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  obtain ⟨k,hk⟩ := (h (ψ ∘ φ) (hψ.comp hφ.tendsto_atTop) K hK).exists
  exact hp (φ k) hk

theorem scales_top (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => scale (n k)^2) atTop atTop := by
  simpa only [sq] using (scale_top hn).atTop_mul_atTop₀ (scale_top hn)

theorem Critical.comp (h : Critical n R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Critical (n ∘ φ) (R ∘ φ) := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,hφ.eventually hb⟩

theorem Sharp.comp (h : Sharp n R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sharp (n ∘ φ) (R ∘ φ) := (show Tendsto _ _ _ from h).comp hφ

theorem Small.comp (h : Small n R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Small (n ∘ φ) (R ∘ φ) := (show Tendsto _ _ _ from h).comp hφ

namespace Sequence

variable {κ : ℝ} (h : Sequence ρ s R κ)
    (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
include h hb

theorem signal_bounded : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 := by
  apply compactness hb
  intro φ hφ K hK
  exact (h.comp hφ).signal hK

theorem before_collapse (hg : Tendsto (fun k => cost (ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply compactness hb
  intro φ hφ K hK
  by_cases hk : K = 0
  · subst K
    exact Metric.tendsto_nhds.mp hK ε hε
  obtain ⟨q,hq,ht⟩ := (h.comp hφ).collapse hK hk
  exact False.elim (hq.ne' (tendsto_nhds_unique ht (hg.comp hφ)))

theorem unbounded (hg : Tendsto (fun k => cost (ρ k)) atTop (𝓝 0)) :
    Tendsto (fun k => s k^2) atTop atTop :=
  h.necessary (h.before_collapse hb hg) hg

theorem bounded_gain {q : ℝ} (hc : ∀ᶠ k in atTop, scale (n k)^2 * cost (ρ k) ≤ q) :
    Tendsto (fun k => cost (ρ k)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=q)).div_atTop (scales_top h.size))
  · filter_upwards [h.centered,h.signal_bounded hb] with k hk hp
    exact (hk.cost_positive hp).le
  filter_upwards [hc] with k hk
  rw [le_div_iff₀ (sq_pos_of_pos (scale_positive _)),mul_comm]
  exact hk

theorem bounded_ratio {q : ℝ} (hR : Sharp n R)
    (hc : ∀ᶠ k in atTop, scale (n k)^2 * cost (ρ k) ≤ q) :
    Tendsto (fun k => cost (ρ k)/target (n k) (s k) 0) atTop (𝓝 1) := by
  have hg := h.bounded_gain hb hc
  exact (h.law (h.before_collapse hb hg) (h.unbounded hb hg) hR).2.1

theorem sharp_lower (hR : Sharp n R) {q : ℝ} (hq : q < Optimal.minimum 1) :
    ∀ᶠ k in atTop, q ≤ scale (n k)^2 * cost (ρ k) := by
  by_contra! hf
  obtain ⟨φ,hφ,hq'⟩ := frequently_iff_seq_forall.mp hf
  have h₁ := h.comp hφ
  have h₂ := hφ.eventually hb
  have hc : ∀ᶠ k in atTop, scale (n (φ k))^2 * cost (ρ (φ k)) ≤ q :=
    Eventually.of_forall fun _ => (hq' _).le
  have hg := h₁.unbounded h₂ (h₁.bounded_gain h₂ hc)
  have hr := (h₁.bounded_ratio h₂ (hR.comp hφ) hc).const_mul (Optimal.minimum 1)
  rw [mul_one] at hr
  obtain ⟨k,hk,hs,ht,hp,hg'⟩ := ((hr.eventually_const_lt hq).and
    ((nonzero hg).and ((target_positive (n:=n ∘ φ) hg).and
      ((h₁.signal_bounded h₂).and h₁.centered)))).exists
  have hv := (hg'.cost_positive hp).le
  have ha := shape_min (div_ne_zero hs (scale_positive ((n ∘ φ) k)).ne')
  rw [←shape_target] at ha
  have hj := mul_le_mul_of_nonneg_right ha (div_nonneg hv ht.le)
  rw [mul_assoc,mul_div_cancel₀ _ ht.ne'] at hj
  exact (hq' k).not_ge (hk.le.trans hj)

theorem optimizer (hR : Sharp n R)
    (hc : Tendsto (fun k => scale (n k)^2 * cost (ρ k)) atTop (𝓝 (Optimal.minimum 1))) :
    Tendsto (fun k => |s k|/scale (n k)) atTop (𝓝 (Optimal.angle 1)) := by
  have hu := (hc.eventually_lt_const (lt_add_one _)).mono fun _ hk => hk.le
  have hg := h.unbounded hb (h.bounded_gain hb hu)
  have hh := hc.div (h.bounded_ratio hb hR hu) one_ne_zero
  rw [div_one] at hh
  have ht : Tendsto (fun k => shape (s k/scale (n k))) atTop (𝓝 (Optimal.minimum 1)) := by
    apply hh.congr'
    filter_upwards [h.centered,h.signal_bounded hb] with k hk hp
    have := hk.cost_positive hp
    rw [Pi.div_apply,←shape_target,div_div_eq_mul_div]
    field_simp
  have hs := (nonzero hg).mono fun k hk => div_ne_zero hk (scale_positive (n k)).ne'
  simpa only [abs_div,abs_of_pos (scale_positive _)] using shape_rigidity hs ht

end Sequence
end Squeezing.GraphCost
