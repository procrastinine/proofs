module

public import Squeezing.WeakAxisInput
public import Squeezing.WeakAxisTorque
public import Squeezing.WeakAxisSpin
public import Squeezing.RadiusFinite

@[expose] public section

/-!
# Spin readings for the exact periodic chain after free evolution
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}

open Clipped.Path (cycleBonds cycleEnergy)
variable {r : ℕ} {y z : ℝ}

open DiffuseSpin MixedNoise Velocity
variable {b : ℕ} {φ : Space N}

theorem shear_value (g t : ℝ) : DiffuseSpin.shear 1 (2*g) t = g*t := by
  unfold DiffuseSpin.shear
  ring

theorem integrate (v : Space N) (hn : 1 < N) (hg : 0 ≤ g)
    (hc : ∀ s ∈ Set.uIcc 0 t, g * ‖count N (flow N g s v)‖ ≤ c) :
    ‖slip (generator N g) 1 (2*g) t v‖ ≤ c * |t| := by
  let H := generator N g
  let f := fun s : ℝ => (translate H (jy N) s - (DiffuseSpin.shear 1 (2*g) s:ℂ) • jz N) v
  let r := fun s : ℝ => translate H (slopeError H 1 (2*g)) s v
  have hf (s : ℝ) : HasDerivAt f (r s) s := by
    let ev := (ContinuousLinearMap.apply ℂ (Space N) v).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt s
      (slip_deriv (symmetric N g) (generator_charge N g) 1 (2*g) s)
  have hr (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : ‖r s‖ ≤ c := by
    dsimp only [r,H]
    rw [translate,mul_apply_eq_comp,mul_apply_eq_comp,
      GraphDynamics.star_time_norm (symmetric _ _),slopeError,
      show (1:ℝ)*(2*g)/2=g by ring,sub_apply,smul_apply]
    exact (torque_bound hn hg (flow N g s v)).trans (hc s hs)
  have hu := (convex_uIcc (𝕜:=ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) hr Set.left_mem_uIcc Set.right_mem_uIcc
  have hz : f 0 = jy N v := by
    simp only [f,shear_value,mul_zero,Complex.ofReal_zero,translate_zero,sub_apply,
      smul_apply,zero_smul,sub_zero]
  rw [hz,sub_zero,Real.norm_eq_abs] at hu
  rw [slip,sub_apply]
  exact hu

namespace Cut
variable (p : Cut N r b g a h φ)
include p

theorem small_slip (t : ℝ) : ‖slip (generator N g) 1 (2*g) t φ‖ ≤
    62*(a+Real.sqrt N/Real.sqrt b)*(1+g*|t|)^3 := by
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.toInterval.large
  let C := 62*(a+Real.sqrt N/Real.sqrt b)
  have hh (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      g * ‖count N (flow N g s φ)‖ ≤ g*(C*(1+g*|t|)^2) := by
    refine mul_le_mul_of_nonneg_left ((p.low_flow s).trans ?_) hg.le
    dsimp only [C]
    have hst : |s| ≤ |t| := at_most hs
    gcongr
  refine (integrate _ p.toWindow.two hg.le hh).trans ?_
  change _ ≤ C * _
  conv_rhs => rw [pow_succ,←mul_assoc]
  have hc : 0 ≤ C*(1+g*|t|)^2 := by dsimp only [C]; positivity
  exact le_trans (le_of_eq (by ring : g*(C*(1+g*|t|)^2)*|t| =
    C*(1+g*|t|)^2*(g*|t|))) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc)

theorem large_spin (s : ℝ) :
    let v := flow N g s (plusX N-φ)
    let A := 11 * Real.sqrt N * Real.sqrt (g*N*b) * (1+g*|s|)
    ‖jy N v‖ ≤ A ∧ ‖jz N v‖ ≤ A := by
  have hg := p.positive
  let v := flow N g s (plusX N-φ)
  let A := 11 * Real.sqrt N * Real.sqrt (g*N*b) * (1+g*|s|)
  have hh : ‖jy N v‖^2 + ‖jz N v‖^2 ≤ A^2 := by
    refine (linear_norm v).trans ((mul_le_mul_of_nonneg_left (p.high_flow s)
      (Nat.cast_nonneg N)).trans ?_)
    dsimp only [A]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ (N:ℝ)*(g*N*b)*(1+g*|s|)^2 by positivity]
  have hn : 0 ≤ A := by dsimp only [A]; positivity
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans hh) hn,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans hh) hn⟩

theorem large_slip (t : ℝ) :
    ‖slip (generator N g) 1 (2*g) t (plusX N-φ)‖ ≤
    22*Real.sqrt N*Real.sqrt (g*N*b)*(1+g*|t|) := by
  have hg := p.positive
  have hi := p.large_spin 0
  simp only [flow_zero,one_apply_eq_self,abs_zero,mul_zero,add_zero,mul_one] at hi
  have ht := (p.large_spin t).1
  rw [slip,sub_apply,sub_apply,smul_apply,shear_value]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add_left (norm_sub_le _ _) _) ?_)
  rw [translate,mul_apply_eq_comp,mul_apply_eq_comp,
    GraphDynamics.star_time_norm (symmetric _ _),norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hg]
  unfold flow at ht
  linear_combination ht + hi.1 + (g*|t|)*hi.2

theorem total_slip (t : ℝ) : ‖slip (generator N g) 1 (2*g) t (plusX N)‖ ≤
    62*(a+Real.sqrt N/Real.sqrt b)*(1+g*|t|)^3 +
    22*Real.sqrt N*Real.sqrt (g*N*b)*(1+g*|t|) := by
  calc
    _ = ‖slip (generator N g) 1 (2*g) t (φ + (plusX N-φ))‖ := by rw [show φ + (plusX N-φ) = plusX N by abel]
    _ ≤ _ := by
      rw [map_add]
      exact (norm_add_le _ _).trans
        (add_le_add (p.small_slip t) (p.large_slip t))

end Cut
end Squeezing.WeakAxis
