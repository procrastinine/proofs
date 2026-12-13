module

public import Quench.Three.Characters.Leading

/-!
# A dominated series estimate for the leading term

After removing the growing modes the series converges to zero at
the cusp. Absolute convergence at one imaginary argument suffices.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {α : Type*} {u : α → ℝ} {c : α → ℂ}

def headCoeff (u : α → ℝ) (c : α → ℂ) (i : α) :=
  if u i = rho 0 then c i else 0

theorem turn_mono {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 1 ≤ z.im) : ‖turn x z‖ ≤ ‖turn x I‖ := by
  rw [turn_norm,turn_norm,I_im,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hz
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hx.le)

theorem head_summable (hs : Summable (fun i => c i * turn (u i) I)) :
    Summable (headCoeff u c) := by
  refine ((hs.div_const (principal I)).norm).of_norm_bounded ?_
  intro i
  unfold headCoeff
  split
  · next h =>
    rw [h,principal,mul_div_cancel_right₀ _ (show turn (rho 0) I ≠ 0 from exp_ne_zero _)]
  rw [norm_zero];exact norm_nonneg _

theorem lead_series (hu : ∀ i, u i = rho 0 ∨ 0 < u i)
    (hs : Summable (fun i => c i * turn (u i) I)) :
    Lead (fun z => ∑' i, c i * turn (u i) z) (∑' i, headCoeff u c i) := by
  let g := fun z i => c i * turn (u i) z - headCoeff u c i * principal z
  have h (i : α) : Tendsto (fun z => g z i) ∞ᵢ (𝓝 ((fun _ => (0:ℂ)) i)) := by
    by_cases hi : u i = rho 0
    · simp [g,headCoeff,hi,principal,tendsto_const_nhds]
    simpa [g,headCoeff,hi] using (turn_zero ((hu i).resolve_left hi)).const_mul (c i)
  have hb : ∀ᶠ z in ∞ᵢ, ∀ i, ‖g z i‖ ≤ ‖c i * turn (u i) I‖ := by
    filter_upwards [(tendsto_comap : Tendsto im ∞ᵢ atTop).eventually (eventually_ge_atTop 1)]
      with z hz
    intro i
    by_cases hi : u i = rho 0
    · simp only [g,headCoeff,hi,principal,ite_true,sub_self,norm_zero];exact norm_nonneg _
    simp only [g,headCoeff,hi,ite_false,zero_mul,sub_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left (turn_mono ((hu i).resolve_left hi) hz) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence hs.norm h hb
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hb] with z hz
  have hg := hs.norm.of_norm_bounded hz
  rw [eq_sub_iff_add_eq,← tsum_mul_right,← hg.tsum_add ((head_summable hs).mul_right _)]
  exact tsum_congr fun i => sub_add_cancel _ _

end Quench.Potts.Three.Modular
end
