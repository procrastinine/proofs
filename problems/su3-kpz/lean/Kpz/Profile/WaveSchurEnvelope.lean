module

public import Kpz.Profile.WaveSchurTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A finite-length upper envelope in the spectral parameter
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


def drift (n : ℕ) := (n:ℝ) + 4*A.L*coeff A.L n

lemma spectral_bound {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    deriv (A.X n) t ≤ (A.drift n - perimeter A.L t)*A.X n t := by
  have ha := (A.bounds n).1
  have hf := A.bounds (n+1)
  have hl := A.length_pos
  obtain ⟨hx,hy⟩ := A.coords_nonneg n t
  have hw : (exp t)⁻¹^2 ≤ 1 := pow_le_one₀ (by positivity) (inverse_le ht)
  have hb : coeff A.L n * (exp t)⁻¹^2 - coeff A.L (n+1) ≤ coeff A.L n := by
    linarith only [hf.1,mul_le_mul_of_nonneg_left hw ha]
  have h₁ := mul_le_mul hb (A.order ht n) hy ha
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hf.2) hx
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hl.le
  change deriv (Axis.X (Picard.coefficient Picard.solution A.L) A.L _ n) t ≤ _
  rw [(Axis.spectral Picard.flow hl.le _ t n).1]
  unfold row drift perimeter X coeff at *
  linarith only [h₃]

lemma slow_bound {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    A.X n t ≤ exp (A.drift n*t - A.L*sinh (2*t)) := by
  let u := fun z => A.L*sinh (2*z) - A.drift n*z
  let f := fun z => exp (u z)*A.X n z
  let v := fun z => exp (u z)*((perimeter A.L z - A.drift n)*A.X n z + deriv (A.X n) z)
  have hd (z : ℝ) : HasDerivAt f (v z) z := by
    have he : HasDerivAt u (perimeter A.L z - A.drift n) z := by
      refine (((((hasDerivAt_id' z).const_mul 2).sinh).const_mul A.L).sub
        ((hasDerivAt_id' z).const_mul (A.drift n))).congr_deriv ?_
      rw [perimeter,cosh_eq,exp_neg,two_mul z,exp_add,← sq,inv_pow]
      ring
    refine (he.exp.mul (((Axis.differentiable _ _ _ n).1 z).hasDerivAt)).congr_deriv ?_
    unfold v X
    ring
  have hm : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt) ?_
    intro z hz
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by linarith only [A.spectral_bound (show 0 ≤ z from interior_subset hz) n])
  have hs := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_rfl) ht ht
  have hz := A.cdf_le 0 n
  rw [cdf,product_zero] at hz
  have hx : A.X n 0 ≤ 1 := by unfold X; nlinarith only [hz]
  have h₀ : f 0 ≤ 1 := by simpa [f,u] using hx
  have hv := hs.trans h₀
  rw [show A.drift n*t - A.L*sinh (2*t) = -u t from (neg_sub _ _).symm,
    exp_neg,← one_div, le_div_iff₀ (exp_pos _),mul_comm]
  exact hv

lemma b_vanishes : Tendsto (coeff A.L) atTop (𝓝 0) := by
  exact squeeze_zero (fun i => (A.bounds i).1)
    (fun i => (le_abs_self _).trans (Picard.flow.factorial A.length_pos.le i))
    (summable_pow_div_factorial (2*A.L)).tendsto_atTop_zero

theorem envelope {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    A.X n t ≤ exp ((n:ℝ)*t - A.L*sinh (2*t)) := by
  have he := ((A.b_vanishes.const_mul (4*A.L)).mul_const t).const_add
    ((n:ℝ)*t - A.L*sinh (2*t))
  rw [mul_zero,zero_mul,add_zero] at he
  refine ge_of_tendsto (continuous_exp.continuousAt.tendsto.comp he) ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  have h := (A.across t hj).trans (A.slow_bound ht j)
  rw [← le_div_iff₀ (exp_pos _),← exp_sub] at h
  rw [Function.comp_apply]
  convert h using 2
  unfold drift
  ring

end Mesh

end Kpz.Profile.Schur

