module

public import Squeezing.TiltedSpinDerivatives

@[expose] public section

/-!
# Taylor control in the prepared root mean square

Along the Heisenberg trajectory, differentiating a cubic polynomial
in the remaining time cancels its first three derivatives. The fourth
derivative is then needed only in the norm of the initial state.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

theorem action_real (z : ℝ) (T : Op N) : (z:ℂ) • T = z • T := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,smul_apply,Complex.coe_smul z (T v)]

def cubic (a t : ℝ) (T : Op N) :=
  T + (t:ℂ) • drift N a T + ((t^2/2:ℝ):ℂ) • drift N a (drift N a T) +
    ((t^3/6:ℝ):ℂ) • drift N a (drift N a (drift N a T))

def path (a t : ℝ) (T : Op N) (s : ℝ) :=
  translate (ideal N a) T s + (t-s) • translate (ideal N a) (drift N a T) s +
    ((t-s)^2/2) • translate (ideal N a) (drift N a (drift N a T)) s +
    ((t-s)^3/6) • translate (ideal N a) (drift N a (drift N a (drift N a T))) s

theorem path_derivative (a t : ℝ) (T : Op N) (s : ℝ) :
    HasDerivAt (path a t T)
      ((((t-s)^3/6:ℝ):ℂ) • translate (ideal N a)
        (drift N a (drift N a (drift N a (drift N a T)))) s) s := by
  have h₁ : HasDerivAt (fun x : ℝ => t-x) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub t
  have h₂ := (h₁.pow 2).div_const 2
  have h₃ := (h₁.pow 3).div_const 6
  have hh := (((derivative a T s).add (h₁.smul (derivative a (drift N a T) s))).add
    (h₂.smul (derivative a (drift N a (drift N a T)) s))).add
    (h₃.smul (derivative a (drift N a (drift N a (drift N a T))) s))
  convert! hh using 1
  rw [action_real]
  norm_num [Pi.pow_apply]
  module

theorem path_start (a t : ℝ) (T : Op N) : path a t T 0 = cubic a t T := by
  simp only [path,cubic,sub_zero,translate_zero,action_real]

theorem path_end (a t : ℝ) (T : Op N) : path a t T t = translate (ideal N a) T t := by
  have hz (U : Op N) : (0:ℝ) • U = 0 := zero_smul ℝ U
  simp [path,hz]

theorem taylor_estimate (hs : 0 ≤ σ) (a t : ℝ) (T : Op N) {M : ℝ}
    (hh : ∀ s : ℝ, rms σ (translate (ideal N a)
      (drift N a (drift N a (drift N a (drift N a T)))) s) ≤ M) :
    rms σ (translate (ideal N a) T t - cubic a t T) ≤ |t|^4/6 * M := by
  have hb : ∀ s ∈ Set.uIcc (0:ℝ) t, rms σ ((((t-s)^3/6:ℝ):ℂ) • translate (ideal N a)
      (drift N a (drift N a (drift N a (drift N a T)))) s) ≤ |t|^3/6 * M := by
    intro s h
    have he : |t-s| ≤ |t| := by
      rcases Set.mem_uIcc.mp h with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (h.1.trans h.2)]
        linarith only [h.1]
      rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (h.1.trans h.2)]
      linarith only [h.2]
    rw [rms,Ward.prepared_smul hs,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,
      abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he _) (by norm_num))
      (hh s) Ward.prepared_nonneg (by positivity)
  have hv := rms_path hs (path_derivative a t T) hb
  rw [path_start,path_end,sub_zero] at hv
  exact hv.trans_eq (by ring)

end Squeezing.TiltedSpin
