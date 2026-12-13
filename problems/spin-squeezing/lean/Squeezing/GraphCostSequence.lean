module

public import Squeezing.GraphCostTransfer

@[expose] public section

/-!
# Shear and contrast throughout the square-root time window
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ}

def Sharp (n : ℕ → ℕ) (R : ℕ → ℝ) :=
  Tendsto (fun k => R k/Real.sqrt (scale (n k))) atTop (𝓝 0)

def Critical (n : ℕ → ℕ) (R : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, |R k|/Real.sqrt (scale (n k)) ≤ C

def Small (n : ℕ → ℕ) (R : ℕ → ℝ) :=
  Tendsto (fun k => R k/Real.sqrt (particles (n k))) atTop (𝓝 0)

theorem particles_top (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => particles (n k)) atTop atTop := by
  exact tendsto_atTop_mono (fun k => show (n k:ℝ) ≤ particles (n k) by
    unfold particles; linarith) (tendsto_natCast_atTop_atTop.comp hn)

theorem scale_top (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => scale (n k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp (particles_top hn)

theorem Sharp.critical (h : Sharp n R) : Critical n R := by
  unfold Sharp at h
  have ht := h.abs
  rw [abs_zero] at ht
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [ht.eventually_lt_const zero_lt_one] with k hk
  simpa only [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] using hk.le

theorem Critical.small (h : Critical n R) (hn : Tendsto n atTop atTop) : Small n R := by
  obtain ⟨C,hC,ht⟩ := h
  unfold Small
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    ((tendsto_const_nhds (x:=C)).div_atTop (scale_top hn))
  filter_upwards [ht] with k hk
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),root_scale,div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right hk (scale_positive _).le

/-- We allow the underlying graph, the observation time and the system
size to vary along any sequence. -/
structure Sequence {n : ℕ → ℕ} (ρ : ∀ k, Op (n k+2)) (s R : ℕ → ℝ) (κ : ℝ := 0) : Prop where
  size : Tendsto n atTop atTop
  finite : ∀ᶠ k in atTop, Transfer (ρ k) (s k) (R k) κ
  strength : Small n R

namespace Sequence

variable {κ : ℝ} (h : Sequence ρ s R κ)

include h

theorem centered : ∀ᶠ k in atTop, Centered (ρ k) :=
  h.finite.mono fun _ hk => hk.centered

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sequence (n:=n ∘ φ) (fun k => ρ (φ k)) (s ∘ φ) (R ∘ φ) κ :=
  ⟨h.size.comp hφ,hφ.eventually h.finite,show Tendsto _ _ _ from
    (show Tendsto _ _ _ from h.strength).comp hφ⟩

variable {K : ℝ} (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))

include ht

theorem contrast_error : Tendsto (fun k => |s k| *R k/particles (n k)) atTop (𝓝 0) := by
  have hu := ht.abs.mul (show Tendsto _ _ _ from h.strength)
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards with k
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_mul_div_comm,←sq,
    Real.sq_sqrt (size_pos _).le]

theorem contrast : Tendsto (fun k => magnetization (ρ k)) atTop (𝓝 (Real.exp (-K^2/2))) := by
  have hu := Diffusive.polarization_limit h.size ht 1
  rw [one_mul] at hu
  have he := (h.contrast_error ht).add
    ((show Tendsto _ _ _ from h.strength).const_mul κ)
  rw [mul_zero,add_zero] at he
  exact close_limit hu he (h.finite.mono fun _ hk => hk.contrast_bound)

theorem signal : ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 :=
  (h.contrast ht).eventually_ne (Real.exp_pos _).ne'

theorem response (hs : ∀ᶠ k in atTop, s k ≠ 0) :
    Tendsto (fun k => cross (ρ k)/s k) atTop (𝓝 (Real.exp (-K^2/2))) := by
  have hu := Diffusive.shear_limit h.size hs ht 1
  rw [one_mul] at hu
  apply close_limit hu (show Tendsto _ _ _ from h.strength)
  filter_upwards [h.finite,hs] with k hk hs'
  rw [←sub_div,abs_div,div_le_iff₀ (abs_pos.mpr hs')]
  exact hk.comparison.shear.trans_eq (by ring)

omit ht in
theorem det_limit {T : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hT : ∀ᶠ k in atTop, 0 < T k)
    (h₀ : Tendsto (fun k => determinant (n k) 1 (s k/particles (n k))/T k) atTop (𝓝 d))
    (he : Tendsto (fun k => |s k| *R k/Real.sqrt (particles (n k))/Real.sqrt (T k))
      atTop (𝓝 0)) :
    Tendsto (fun k => spinDet (ρ k)/T k) atTop (𝓝 d) := by
  have hh : Tendsto (fun k => Real.sqrt (spinDet (ρ k)/T k)) atTop (𝓝 (Real.sqrt d)) := by
    apply close_limit h₀.sqrt he
    filter_upwards [h.finite,hT] with k hk ht'
    rw [Real.sqrt_div' _ ht'.le,Real.sqrt_div' _ ht'.le,←sub_div,abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hk.residual (Real.sqrt_nonneg _)
  have hu := hh.pow 2
  rw [Real.sq_sqrt hd] at hu
  apply hu.congr'
  filter_upwards [h.finite,hT] with k hk ht'
  exact Real.sq_sqrt (div_nonneg hk.centered.det_nonnegative ht'.le)

/-- At a nonzero fraction of the square-root time the cost has a
strictly positive limit. -/
theorem collapse (hK : K ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ Tendsto (fun k => cost (ρ k)) atTop (𝓝 q) := by
  have hs : ∀ᶠ k in atTop, s k ≠ 0 := by
    filter_upwards [ht.eventually_ne hK] with k hk
    exact (div_ne_zero_iff.mp hk).1
  have hd := Diffusive.finite_positive one_ne_zero hK
  have he : Tendsto (fun k => |s k| *R k/Real.sqrt (particles (n k))/
      Real.sqrt (particles (n k))) atTop (𝓝 0) := by
    apply (h.contrast_error ht).congr'
    filter_upwards with k
    rw [div_div,←sq,Real.sq_sqrt (size_pos _).le]
  have hv := h.det_limit hd.le (Eventually.of_forall fun _ => size_pos _)
    (Diffusive.determinant_limit h.size hs ht 1) he
  have hb : Tendsto (fun k => cross (ρ k)/Real.sqrt (particles (n k))) atTop
      (𝓝 (Real.exp (-K^2/2)*K)) := by
    apply ((h.response ht hs).mul ht).congr'
    filter_upwards [hs] with k hk
    rw [div_mul_div_cancel₀ hk]
  have hy := add_regression (Eventually.of_forall fun _ => (size_pos _).le) hv hb
  have hc := cost_from_moments (Real.exp_pos _).ne' (by positivity) h.centered
    (particles_top h.size) (h.contrast ht) hy hv
  exact ⟨_,by positivity,hc⟩

end Sequence
end Squeezing.GraphCost
