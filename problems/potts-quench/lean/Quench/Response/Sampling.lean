module

public import Quench.Response.LaboratoryResponse
public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Sampling and aliasing

At a real lattice scale n the scaled first Brillouin zone extends to π n.
For a compactly supported function with a quadratic Fourier bound, Poisson
summation gives a sampling error of order n⁻² throughout this zone. The
constant depends only on the Fourier bound. In particular the estimate
applies to families of tests with an additional frequency parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics
open scoped FourierTransform ContDiff

namespace Quench

def latticeSum (n : ℝ) (f : ℝ → ℂ) := (n : ℂ)⁻¹ * ∑' j : ℤ, f (j/n)

def packetC (f : ℝ → ℂ) (p : ℝ) := ∫ X : ℝ, wave p X * f X

def sample (n : ℝ) (f : ℝ → ℂ) (p : ℝ) :=
  latticeSum n (fun X => wave p X * f X)

def aliasMass := ∑' m : ℤ, ((m:ℝ)^2)⁻¹

theorem aliasMass_nonneg : 0 ≤ aliasMass := tsum_nonneg fun _ => by positivity

theorem aliasMass_summable : Summable (fun m : ℤ => ((m:ℝ)^2)⁻¹) := by
  simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs] using
    Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2)

variable {n p C : ℝ} {f : ℝ → ℂ}

theorem alias_weight (hn : 0 < n) (hp : |p| ≤ Real.pi * n) {m : ℤ} (hm : m ≠ 0) :
    softWeight (p-2*Real.pi*m*n) ≤ (n^2)⁻¹ * ((m:ℝ)^2)⁻¹ := by
  have hm' : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have ht := abs_sub_abs_le_abs_sub (2*Real.pi*m*n) p
  rw [abs_sub_comm, abs_mul, abs_mul, abs_of_pos hn,
    abs_of_pos (by positivity : 0 < 2*Real.pi)] at ht
  have h : n * |(m:ℝ)| ≤ 1 + |p-2*Real.pi*m*n| := by
    have hi : Real.pi*n ≤ Real.pi*n * |(m:ℝ)| :=
      le_mul_of_one_le_right (by positivity) hm'
    have hj : n * |(m:ℝ)| ≤ Real.pi * (n * |(m:ℝ)|) :=
      le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])
    linarith
  rw [softWeight, inv_pow, ← mul_inv, ← sq_abs (m:ℝ), ← mul_pow]
  have hm0 : 0 < |(m:ℝ)| := by linarith
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) h _)

theorem scaled_fourier (hn : 0 < n) (f : ℝ → ℂ) (p m : ℝ) :
    𝓕 (fun r : ℝ => wave p (r/n) * f (r/n)) m =
      (n : ℂ) * packetC f (p-2*Real.pi*m*n) := by
  rw [Real.fourier_real_eq_integral_exp_smul, packetC, ← real_smul]
  have he := Measure.integral_comp_div (fun X => wave (p-2*Real.pi*m*n) X * f X) n
  rw [abs_of_pos hn] at he
  rw [← he]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, wave, wave, ← Complex.exp_add, ← add_mul, ← ofReal_add]
  rw [show -2*Real.pi*r*m + p*(r/n) = (p-2*Real.pi*m*n)*(r/n) by field_simp; ring]

theorem sampled_poisson (hn : 0 < n) (hc : Continuous f) (hk : HasCompactSupport f)
    (hs : Summable (fun m : ℤ => packetC f (p-2*Real.pi*m*n))) :
    sample n f p = ∑' m : ℤ, packetC f (p-2*Real.pi*m*n) := by
  let g := fun r => wave p (r/n) * f (r/n)
  have hg : Continuous g := by unfold g wave; fun_prop
  have hkg : HasCompactSupport g := by
    have h := hk.comp_homeomorph (Homeomorph.mulRight₀ n⁻¹ (inv_ne_zero hn.ne'))
    have hf : HasCompactSupport (fun r => f (r/n)) := by
      simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using h
    exact hf.mul_left
  have ho : g =O[cocompact ℝ] (fun r : ℝ => |r| ^ (-(2:ℝ))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hkg.isCompact.compl_mem_cocompact] with r hr
    rw [image_eq_zero_of_notMem_tsupport hr, norm_zero, one_mul]
    exact norm_nonneg _
  have hi : Summable (fun m : ℤ => 𝓕 g (m:ℝ)) := by
    simpa only [g, scaled_fourier hn] using hs.mul_left (n:ℂ)
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg one_lt_two ho hi 0
  simp only [g, zero_add, scaled_fourier hn, AddCircle.coe_zero, fourier_eval_zero, mul_one,
    tsum_mul_left] at he
  rw [sample, latticeSum, he, inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hn.ne')]

/-- A uniform error estimate throughout the scaled Brillouin zone. -/
theorem sample_bound (hn : 0 < n) (hp : |p| ≤ Real.pi*n)
    (hc : Continuous f) (hk : HasCompactSupport f) (hC : 0 ≤ C)
    (hb : ∀ u, ‖packetC f u‖ ≤ C * softWeight u) :
    ‖sample n f p - packetC f p‖ ≤ C * (n^2)⁻¹ * aliasMass := by
  let g := fun m : ℤ => packetC f (p-2*Real.pi*m*n)
  let h := fun m : ℤ => if m = 0 then packetC f p else 0
  have he : Summable h := summable_of_ne_finset_zero (s := {0}) (by simp [h]; tauto)
  have hs := aliasMass_summable.mul_left (C * (n^2)⁻¹)
  have hbound (m : ℤ) : ‖g m - h m‖ ≤ C * (n^2)⁻¹ * ((m:ℝ)^2)⁻¹ := by
    by_cases hm : m = 0
    · simp [hm,g,h]
    rw [mul_assoc C]
    simp only [g,h,ite_eq_right hm,sub_zero]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (alias_weight hn hp hm) hC)
  have hsub : Summable (fun m => g m - h m) := hs.of_norm_bounded hbound
  have hg : Summable g := by
    simpa only [sub_add_cancel] using hsub.add he
  have hsum : ∑' m, h m = packetC f p := by simp [h]
  rw [sampled_poisson hn hc hk hg, ← hsum, ← hg.tsum_sub he]
  refine (norm_tsum_le_tsum_norm hsub.norm).trans
    ((hsub.norm.tsum_le_tsum hbound hs).trans_eq ?_)
  rw [tsum_mul_left, aliasMass]

end Quench
end
