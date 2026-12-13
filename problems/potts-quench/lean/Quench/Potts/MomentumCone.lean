module

public import Quench.Potts.RowPair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Momentum bounds and their scaling limits

A gap bound in inverse circumference units gives a bound in the
same units on the principal momentum. In the scaling limit the
chord in the speed inequality can be replaced by the arc itself.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Potts

variable {ι : Type*} {n : ℕ} {N : ι → ℕ} {f : Filter ι}
  {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l x p : ℝ}

namespace RowLine

variable (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

theorem momentum_chord (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    (n:ℝ)*(2*|sin (L.momentum/2)|) ≤ n*L.gap Ω l + (q C-1)/2 := by
  have hs := L.speed_momentum Ω hn hq hl hl'
  rw [norm_sub_rev,mul_comm (L.momentum:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_comm,← le_div_iff₀
      (velocity_pos hl hl')] at hs
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity),sub_le_iff_le_add] at hm
  exact hm

theorem momentum_bound (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    |(n:ℝ)*L.momentum| ≤ π/2*(n*L.gap Ω l+(q C-1)/2) := by
  have hx : |L.momentum| ≤ π := abs_le.mpr ⟨L.momentum_mem.1.le,L.momentum_mem.2⟩
  have hs := mul_abs_le_abs_sin (x := L.momentum/2)
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hs
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.momentum_chord Ω hn hq hl hl')
    (by positivity : 0 ≤ π/2))
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

theorem momentum_sinc (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    |(n:ℝ)*L.momentum*sinc (L.momentum/2)| ≤ n*L.gap Ω l+(q C-1)/2 := by
  refine le_trans (le_of_eq ?_) (L.momentum_chord Ω hn hq hl hl')
  have he : L.momentum * sinc (L.momentum/2) = 2*sin (L.momentum/2) := by
    by_cases hp : L.momentum = 0
    · simp [hp]
    rw [sinc_of_ne_zero (div_ne_zero hp two_ne_zero)]
    field_simp
  rw [mul_assoc,he,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_pos (by norm_num : (0:ℝ)<2)]

variable {L : ∀ i, RowLine C (finRotate (N i))}

theorem momentum_integral [f.NeBot]
    (hp : Tendsto (fun i => (N i:ℝ)*(L i).momentum) f (𝓝 p)) :
    ∃ k : ℤ, p = 2*π*k := by
  have h := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    (hp.div_const (2*π)) (Eventually.of_forall fun i => by
      obtain ⟨k,hk⟩ := (L i).integer_momentum
      exact ⟨k,hk.symm⟩)
  obtain ⟨k,hk⟩ := h
  exact ⟨k,((div_eq_iff (by positivity)).mp hk.symm).trans (mul_comm _ _)⟩

theorem momentum_limit [f.NeBot] (Ω : ∀ i, Vacuum (finRotate (N i)) C)
    (hn : Tendsto N f atTop) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hx : Tendsto (fun i => (N i:ℝ)*(L i).gap (Ω i) l) f (𝓝 x))
    (hp : Tendsto (fun i => (N i:ℝ)*(L i).momentum) f (𝓝 p)) :
    |p| ≤ x+(q C-1)/2 := by
  have hn' : Tendsto (fun i => (N i:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hn
  have h₀ : Tendsto (fun i => (L i).momentum) f (𝓝 0) := by
    refine (hp.div_atTop hn').congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel_left₀ _ (by positivity)
  have hs := continuous_sinc.continuousAt.tendsto.comp (h₀.div_const 2)
  rw [zero_div,sinc_zero] at hs
  have hv := (hp.mul hs).abs
  rw [mul_one] at hv
  refine le_of_tendsto_of_tendsto hv (hx.add_const _) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (L i).momentum_sinc (Ω i) hi hq hl hl'

end RowLine

end Quench.Potts
end
