import Kpz.Profile.WaveSpatial
import Kpz.Transport.CutFourier

/-!
# Scaling of the limiting classical phase

The entire two-variable limit can be recovered from the charge
profile. Its value at zero time is half the spatial separation,
by the exact lattice average of the Fejér quotient. The difference
at positive time follows from scaling and the inverse transform.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
  {Ψ : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}

/-- The spatial covariance at a time separation t. -/
def scaledGamma (G : ℝ → ℝ) (t x : ℝ) : ℝ :=
  |t|^(2/3:ℝ) * gamma G (x / |t|^(2/3:ℝ))

@[simp] lemma scaledGamma_zero (G : ℝ → ℝ) (x : ℝ) : scaledGamma G 0 x = 0 := by
  simp [scaledGamma,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

@[simp] lemma scaledGamma_one (G : ℝ → ℝ) (x : ℝ) : scaledGamma G 1 x = gamma G x := by
  simp [scaledGamma]

lemma phaseMean_scale (q : Matrix (Fin d) (Fin d) ℂ) {a : ℝ} (ha : 0 < a)
    (N x t : ℝ) :
    phaseMean q N (a^2*x) (a^3*t) = a^2*phaseMean q (a*N) x t := by
  rw [phaseMean,phaseMean,show a^2*x*N^2=x*(a*N)^2 by ring,
    show a^3*t*N^3=t*(a*N)^3 by ring,mul_pow a N 2,div_mul_eq_div_div_swap,
    mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]

lemma phaseMean_space (q : Matrix (Fin d) (Fin d) ℂ) (N x t : ℝ) :
    phaseMean q N x t = phaseMean q N |x| t := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  simp only [phaseMean,abs_of_nonpos h,neg_mul,cos_neg]

lemma phaseMean_time (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (N x t : ℝ) :
    phaseMean q N x t = phaseMean q N x |t| := by
  simp only [phaseMean,chargeCos_abs_time hH h0 ht]

lemma phaseMean_unit (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {n : ℕ} (hn : 0 < n) :
    phaseMean q (√(n:ℝ)) 1 0 = 1/2 := by
  have h (k : ℝ) : chargeCos q k 0 = 1 := by
    let _ : IsProbabilityMeasure (Sk q k) := (swapBond d).Sk_prob hH h0 ht k
    simp only [chargeCos_integral hH h0 ht,mul_zero,cos_zero,integral_const,probReal_univ,one_smul]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∫ k, fejerQ n k ∂brillouin) = n := by
    simpa only [Int.cast_zero,abs_zero,sub_zero,zero_mul,cos_zero,one_mul,max_eq_left hp.le]
      using (fejerQ_coeff n 0).2
  have hq (k : ℝ) : (1-cos (n*k))/Dk k^2 = fejerQ n k/2 := by
    rw [Dk_sq,show 2-2*cos k = 2*(1-cos k) by ring,div_mul_eq_div_div_swap]
    rfl
  simp only [phaseMean,sq_sqrt hp.le,one_mul,zero_mul,h,mul_one,hq,integral_div,he]
  field_simp

namespace CommonPhaseLimit

variable (h : CommonPhaseLimit (phaseMean q) Ψ Φ)
include h

lemma scale {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    Φ (a^2*x) (a^3*t) = a^2 * Φ x t := by
  have hn : Tendsto (fun N : ℝ => a*N) atTop atTop := tendsto_id.const_mul_atTop ha
  refine tendsto_nhds_unique (h.physical_tendsto _ _)
    ((((h.physical_tendsto x t).comp hn).const_mul (a^2)).congr fun N => ?_)
  exact (phaseMean_scale q ha N x t).symm

lemma initial (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (x : ℝ) :
    Φ x 0 = |x|/2 := by
  have hu : Φ 1 0 = 1/2 := by
    have hn : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique ((h.physical_tendsto 1 0).comp hn) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (phaseMean_unit hH h0 ht hn).symm
  have hx : Φ x 0 = Φ |x| 0 := tendsto_nhds_unique (h.physical_tendsto x 0)
    ((h.physical_tendsto |x| 0).congr fun N => (phaseMean_space q N x 0).symm)
  rw [hx]
  by_cases hz : x = 0
  · have he := h.scale (by norm_num : (0:ℝ)<2) 0 0
    norm_num at he
    rw [hz,abs_zero]
    linarith
  have he := h.scale (Real.sqrt_pos.mpr (abs_pos.mpr hz)) 1 0
  rw [sq_sqrt (abs_nonneg _),mul_one,mul_zero,hu] at he
  linarith

theorem formula (hg : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (x t : ℝ) :
    Φ x t = (|x|+scaledGamma G t x)/2 := by
  by_cases hz : t = 0
  · rw [hz,scaledGamma_zero,add_zero,h.initial hH h0 ht]
  have hp := abs_pos.mpr hz
  have he : Φ x t = Φ x |t| := tendsto_nhds_unique (h.physical_tendsto x t)
    ((h.physical_tendsto x |t|).congr fun N => (phaseMean_time hH h0 ht N x t).symm)
  let U := |t|^(2/3:ℝ)
  have hu : 0 < U := by unfold U; positivity
  have hs := h.scale (Real.rpow_pos_of_pos hp (1/3)) (x/U) 1
  rw [scale_cube hp,scale_square hp,mul_one,mul_div_cancel₀ _ hu.ne'] at hs
  have hi := (hg.inverse_formula hd hH h0 ht h (x/U)).1
  rw [h.initial hH h0 ht,abs_div,abs_of_pos hu] at hi
  rw [he,hs,scaledGamma,gamma]
  change U * Φ (x/U) 1 = (|x|+U*(2*inverseWave G (x/U)))/2
  rw [hi]
  field_simp
  ring

end CommonPhaseLimit
end Kpz.Profile
