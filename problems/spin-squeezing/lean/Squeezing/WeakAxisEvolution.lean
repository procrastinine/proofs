module

public import Squeezing.WeakAxisMoment

@[expose] public section

/-!
# Propagating the first and second reversal counts along the chain evolution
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

open Velocity

def flow (N : ℕ) [NeZero N] (g t : ℝ) := propagator (generator N g) t

theorem symmetric (N : ℕ) [NeZero N] (g : ℝ) :
    (generator N g).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (generator_star _ _)

theorem flow_zero : flow N g 0 = 1 := by
  rw [flow,propagator,Complex.ofReal_zero,mul_zero]
  exact expo_zero (generator N g)

theorem flow_norm (v : Space N) : ‖flow N g t v‖ = ‖v‖ :=
  GraphDynamics.time_norm (symmetric N g) t v

theorem commute_budget (N : ℕ) [NeZero N] (g a : ℝ) :
    Commute (generator N g) (budget N g a) :=
  (commute_scale (Commute.refl (generator N g)) (2:ℂ)).add_right
    (commute_scale (Commute.one_right _) ((4*g*a:ℝ):ℂ))

theorem flow_budget (v : Space N) :
    budget N g a (flow N g t v) = flow N g t (budget N g a v) :=
  DFunLike.congr_fun (propagator_commutes (commute_budget N g a) t).symm.eq v

theorem conserved (v : Space N) (t : ℝ) :
    expval (budget N g a) (flow N g t v) = expval (budget N g a) v := by
  rw [flow,←translated_form,translate_unchanged (symmetric N g) (commute_budget _ _ _)]

theorem change_in_time (L : Op N) (v : Space N) (t : ℝ) :
    HasDerivAt (fun s => expval L (flow N g s v))
      (expval (torque (generator N g) L) (flow N g t v)) t := by
  let ev := Complex.reCLM.comp
    (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (Space N) v)).restrictScalars ℝ)
  simp only [flow,←translated_form]
  exact ev.hasFDerivAt.comp_hasDerivAt t (derivative_at (symmetric N g) L t)

/-- The natural time variable is anisotropy times physical time. -/
theorem growth {f d : ℝ → ℝ} {C : ℝ} (hg : 0 < g)
    (hf : ∀ s, 0 < f s)
    (hd : ∀ s, HasDerivAt (fun r => f r ^ 2) (d s) s)
    (hb : ∀ s c, 1 ≤ c → c * |d s| ≤ 2*f s*(g*f s + C*c^2)) (t : ℝ) :
    f t ≤ (f 0 + C*|t|)*(1 + g*|t|) := by
  let F (s : ℝ) := f (s/g)
  have he (s : ℝ) : HasDerivAt (fun r => F r ^ 2) (d (s/g)/g) s := by
    have hh := (hd (s/g)).comp s ((hasDerivAt_id' s).div_const g)
    simpa only [F,Function.comp_def,mul_one_div] using hh
  have ha (s c : ℝ) (hc : 1 ≤ c) :
      c * |d (s/g) / g| ≤ 2 * F s * (F s + C/g * c^2) := by
    rw [abs_div,abs_of_pos hg,←mul_div_assoc,div_le_iff₀ hg]
    apply (hb _ _ hc).trans_eq
    dsimp only [F]
    field_simp
  have h := Radius.quadratic_growth (f:=F) (g:=fun s => d (s/g)/g)
      (fun _ => hf _) he ha (g*t)
  rw [abs_mul,abs_of_pos hg,←mul_assoc (C/g),div_mul_cancel₀ _ hg.ne'] at h
  simpa only [F,mul_div_cancel_left₀ _ hg.ne',zero_div] using h

theorem active (g t : ℝ) (hv : v ≠ 0) : 0 < ‖count N (flow N g t v)‖ :=
  lt_of_lt_of_le (by rw [flow_norm]; exact norm_pos_iff.mpr hv) (count_norm _)

namespace Interval
variable (p : Interval N r g a)
include p

theorem moment_flow (v : Space N) (t : ℝ) :
    ‖count N (flow N g t v)‖ ≤
      (‖count N v‖ + 10*‖budget N g a v‖*|t|)*(1+g*|t|) := by
  by_cases hv : v = 0
  · simp [hv]
  let D := count N * count N
  let T := torque (generator N g) D
  have hd (s : ℝ) :
      HasDerivAt (fun r => ‖count N (flow N g r v)‖^2) (expval T (flow N g s v)) s := by
    simpa only [D,T,square_form (count_star _)] using change_in_time (g:=g) D v s
  have hh (s c : ℝ) (hc : 1 ≤ c) := p.moment hc (flow N g s v)
  simp only [flow_budget,flow_norm] at hh
  have h := growth (f:=fun s => ‖count N (flow N g s v)‖)
    (d:=fun s => expval T (flow N g s v)) p.positive (fun s => active g s hv) hd hh t
  simpa only [flow_zero,one_apply_eq_self] using h

theorem mean_flow (v : Space N) (t : ℝ) :
    expval (count N) (flow N g t v) ≤
      (expval (count N) v + 2*expval (budget N g a) v*|t|)*(1+g*|t|) := by
  by_cases hv : v = 0
  · simp [hv,expval]
  let f (s : ℝ) := expval (count N) (flow N g s v)
  let d (s : ℝ) := expval (torque (generator N g) (count N)) (flow N g s v)
  have hf (s : ℝ) : 0 < f s := (show 0 < ‖flow N g s v‖^2 by
      rw [flow_norm]; exact pow_pos (norm_pos_iff.mpr hv) _).trans_le (count_nn _)
  have hd (s : ℝ) : HasDerivAt (fun r => f r ^ 2) (2*f s*d s) s := by
    have he : HasDerivAt f (d s) s := change_in_time _ _ _
    simpa [Pi.pow_def] using he.pow 2
  have hh (s c : ℝ) (hc : 1 ≤ c) : c * |2*f s*d s| ≤
      2 * f s * (g*f s + 2*expval (budget N g a) v*c^2) := by
    rw [abs_mul,abs_of_pos (mul_pos (by norm_num) (hf s)),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) (hf s)).le
    have h := p.drive (flow N g s v) hc
    rw [conserved] at h
    simpa only [d,f,mul_assoc,mul_comm,mul_left_comm] using h
  have h := growth (d:=fun s => 2*f s*d s) p.positive hf hd hh t
  simpa only [f,flow_zero,one_apply_eq_self] using h

end Interval
end Squeezing.WeakAxis
