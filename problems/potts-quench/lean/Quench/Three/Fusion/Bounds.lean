module

public import Quench.Three.Fusion.Holomorphic
public import Quench.Potts.RowLineNorm
public import Quench.Potts.Analytic.StripInversion

/-!
# The central strip in the three-state fusion equations

The operator inversion estimate bounds the eigenvalues of the shifted
row uniformly in the circumference and in the chosen eigenvector. Real
arguments are included by taking limits normal to the real axis.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℂ}

theorem approach (t : ℂ) :
    Tendsto (fun x : ℝ => t + x * Complex.I) (𝓝[>] 0) (𝓝 t) := by
  have h : ContinuousAt (fun x : ℝ => t + x * Complex.I) 0 := by fun_prop
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) h.tendsto)

theorem off_real {f g : ℂ → ℂ} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (he : ∀ z : ℂ, z.im ≠ 0 → f z = g z) : f t = g t := by
  by_cases ht : t.im = 0
  · refine tendsto_nhds_unique ((hf.tendsto.comp (approach t)).congr' ?_)
      (hg.tendsto.comp (approach t))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact he _ (by simpa [ht] using (show 0 < x from hx).ne')
  exact he t ht

theorem scale_tan (t : ℂ) : scale t = Complex.tan (Real.pi * t/2) := by
  rw [scale, Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 1
  ring

theorem ell_upper : ell < Real.pi/2 := by unfold ell; linarith [Real.pi_pos]

theorem ell_three : q Colour = (2 * Real.cos ell)^2 := three_colours.1

namespace Level

variable (L : Level n)

theorem first_strip (hn : 0 < n) (ht : t ∈ strip) :
    L.y t = parityFactor n * scale t ^ (2*n) * L.z t := by
  have h : |t.re| ≤ 1/2 := ht
  refine off_real (L.y_diff (.inl (by linarith))).continuousAt
    ((continuousAt_const.mul ((scale_diff ht).continuousAt.pow _)).mul (L.z_diff (.inl (by linarith))).continuousAt) ?_
  intro z hz
  change L.y z = parityFactor n * scale z ^ (2*n) * L.z z
  rw [scale_tan, L.first hn hz]

theorem second_strip (hn : 0 < n) (ht : |t.re| < 3/2) :
    L.z (t-1/2) * L.z (t+1/2) = 1 + L.w t := by
  have h := abs_lt.mp ht
  have hm : |(t-1/2).re| < 2 := by simp [abs_lt]; constructor <;> linarith
  have hp : |(t+1/2).re| < 2 := by simp [abs_lt]; constructor <;> linarith
  refine off_real (f := fun s => L.z (s-1/2) * L.z (s+1/2))
    (g := fun s => 1 + L.w s) ?_ ?_ (fun _ h' => L.second hn h')
  · exact ((L.z_diff (.inl hm)).continuousAt.comp (f := fun z => z-1/2) (by fun_prop)).mul
      ((L.z_diff (.inl hp)).continuousAt.comp (f := fun z => z+1/2) (by fun_prop))
  · exact continuousAt_const.add (L.w_diff (.inl ht)).continuousAt

theorem y_bound (hn : 0 < n) (ht : t ∈ strip) :
    ‖L.y t‖ ≤ 2 * ‖scale t‖^(2*n) := by
  apply (L.norm_value_le (L.y_action t)).trans
  have h := strip_inversion hn ell_three ell_pos.le ell_upper ht
  norm_num [Y, remainder, Colour, scale] at h ⊢
  exact h

theorem z_bound_ne (hn : 0 < n) (ht : t ∈ strip) (hne : t ≠ 0) :
    ‖L.z t‖ ≤ 2 := by
  have h := L.y_bound hn ht
  rw [L.first_strip hn ht, norm_mul, norm_mul, parityFactor_norm, one_mul, norm_pow, mul_comm] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr (scale_ne ht hne)) _)

theorem z_bound (hn : 0 < n) (ht : t ∈ strip) :
    ‖L.z t‖ ≤ 2 := by
  by_cases heq : t = 0
  · subst t
    have h := (L.z_diff (t := 0) (.inl (by norm_num))).continuousAt.tendsto
    refine le_of_tendsto (h.comp (approach 0)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact L.z_bound_ne hn (by simp [strip]) (by simp [hx'.ne'])
  exact L.z_bound_ne hn ht heq

end Level

end Quench.Potts.Three.Spectral
end
