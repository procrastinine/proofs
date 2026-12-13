module

public import Kpz.Profile.WaveUniformDisk
public import Kpz.Profile.WaveUniformExterior
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# From exterior powers to a bound on the root mean square stretch

The derivative at the centre of a half disk has real eigenvalues
after multiplication by minus i. Partial sums of those eigenvalues
are bounded by integrals of partial sums of the logarithms of the
singular values. Summation by parts and Cauchy–Schwarz give the same
comparison for the second norms, also after averaging over samples.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n : ℕ} {R : ℝ}

/-- A vector with the larger partial sums has a larger pairing with
the decreasing vector, provided their total sums agree. -/
lemma compare_partial {f g : ℕ → ℝ} (hs : AntitoneOn f (Iio n))
    (hh : ∀ k ≤ n, ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range k, g i)
    (he : ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i) :
    ∑ i ∈ Finset.range n, (f i)^2 ≤ ∑ i ∈ Finset.range n, f i * g i := by
  rw [← sub_nonneg]
  simp only [← Finset.sum_sub_distrib,pow_two,← smul_eq_mul,← smul_sub]
  rw [Finset.sum_range_by_parts,Finset.sum_sub_distrib,← he,sub_self,smul_zero,
    zero_sub,neg_nonneg]
  apply Finset.sum_nonpos
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [smul_eq_mul,Finset.sum_sub_distrib]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hs (mem_Iio.mpr (by omega)) (mem_Iio.mpr (by omega)) (Nat.le_succ i)))
    (sub_nonneg.mpr (hh _ (by omega)))

/-- The norm before division by the square root of the dimension. -/
def rankSize (ν : Measure Ξ) (n : ℕ) (f : ℕ → Ξ → ℝ) :=
  √(∑ i ∈ Finset.range n, ∫ ξ, (f i ξ)^2 ∂ν)

lemma rankSize_nonneg (ν : Measure Ξ) (n : ℕ) (f : ℕ → Ξ → ℝ) : 0 ≤ rankSize ν n f :=
  Real.sqrt_nonneg _

lemma rankSize_sq (ν : Measure Ξ) (n : ℕ) (f : ℕ → Ξ → ℝ) :
    rankSize ν n f^2 = ∑ i ∈ Finset.range n, ∫ ξ, (f i ξ)^2 ∂ν :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

private lemma rank_cauchy {f g : Ξ → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ ξ, f ξ * g ξ ∂ν) ≤ √(∫ ξ, f ξ^2 ∂ν) * √(∫ ξ, g ξ^2 ∂ν) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (f := fun y => ‖f y‖) (g := fun y => ‖g y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at h
  refine (integral_mono (hf.integrable_mul hg) (hf.norm.integrable_mul hg.norm) ?_).trans ?_
  · intro ξ
    simp only [Pi.mul_apply,Real.norm_eq_abs,← abs_mul,le_abs_self]
  simpa only [Pi.mul_apply,Real.norm_eq_abs] using h

lemma ranks_cauchy {f g : ℕ → Ξ → ℝ} (hf : ∀ i < n, MemLp (f i) 2 ν)
    (hg : ∀ i < n, MemLp (g i) 2 ν) :
    (∫ ξ, ∑ i ∈ Finset.range n, f i ξ * g i ξ ∂ν) ≤ rankSize ν n f * rankSize ν n g := by
  rw [integral_finsetSum _ (f:=fun i ξ => f i ξ * g i ξ) (fun i hi =>
    (hf i (Finset.mem_range.mp hi)).integrable_mul (hg i (Finset.mem_range.mp hi)))]
  have hs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun i => √(∫ ξ, f i ξ^2 ∂ν)) (fun i => √(∫ ξ, g i ξ^2 ∂ν))
  have he (h : ℕ → Ξ → ℝ) (i : ℕ) :
      (√(∫ ξ, h i ξ^2 ∂ν))^2 = ∫ ξ, h i ξ^2 ∂ν :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp only [he] at hs
  exact (Finset.sum_le_sum fun i hi =>
    rank_cauchy (hf i (Finset.mem_range.mp hi)) (hg i (Finset.mem_range.mp hi))).trans hs

def semicircle := volume.restrict (Ioc (0:ℝ) π)

instance : IsFiniteMeasure semicircle := by unfold semicircle; infer_instance

def pairing (n : ℕ) (f : ℕ → Ξ → ℝ) (g : ℝ → ℕ → Ξ → ℝ) (ξ : Ξ) (θ : ℝ) :=
  (∑ i ∈ Finset.range n, f i ξ * g θ i ξ) * sin θ

omit [MeasurableSpace Ξ] in
lemma RankMajorant.pair {f : ℕ → Ξ → ℝ} {g : ℝ → ℕ → Ξ → ℝ} {ξ : Ξ}
    (h : RankMajorant n R (fun i => f i ξ) (fun θ i => g θ i ξ))
    (hi : ∀ i < n, Integrable (fun θ => g θ i ξ * sin θ) semicircle) :
    ∑ i ∈ Finset.range n, f i ξ^2 ≤ 2/(π*R) * ∫ θ, pairing n f g ξ θ ∂semicircle := by
  refine (compare_partial h.ordered h.partial_sum h.total).trans_eq ?_
  have hi' (i : ℕ) (hi₀ : i ∈ Finset.range n) :
      Integrable (fun θ => f i ξ * g θ i ξ * sin θ) semicircle := by
    simp only [mul_assoc]
    exact (hi _ (Finset.mem_range.mp hi₀)).const_mul _
  simp only [pairing,Finset.sum_mul]
  rw [integral_finsetSum _ hi',Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,integral_const_mul,intervalIntegral.integral_of_le pi_pos.le,semicircle]
  ring


/-- A measurable spectrum at the centre and on the arc. -/
structure Spectrum (ν : Measure Ξ) (n : ℕ) (R : ℝ)
    (f : ℕ → Ξ → ℝ) (g : ℝ → ℕ → Ξ → ℝ) : Prop where
  derivative : ∀ i < n, MemLp (f i) 2 ν
  boundary : ∀ θ ∈ Icc (0:ℝ) π, ∀ i < n, MemLp (g θ i) 2 ν
  joint : ∀ i < n, Measurable (fun x : Ξ × ℝ => g x.2 i x.1)
  data : ∀ᵐ ξ ∂ν, RankData n R (fun i => f i ξ) (fun θ i => g θ i ξ)

variable {f : ℕ → Ξ → ℝ} {g : ℝ → ℕ → Ξ → ℝ}

lemma Spectrum.measurable [SFinite ν] (h : Spectrum ν n R f g) :
    Measurable (fun θ => rankSize ν n (g θ)) := by
  apply Measurable.sqrt
  apply Finset.measurable_sum
  intro i hi
  exact (StronglyMeasurable.integral_prod_left (μ := ν) (f := fun ξ θ => g θ i ξ ^ 2)
    ((h.joint i (Finset.mem_range.mp hi)).pow_const 2).stronglyMeasurable).measurable

lemma Spectrum.arcs (h : Spectrum ν n R f g) :
    ∀ᵐ ξ ∂ν, ∀ i < n, Integrable (fun θ => g θ i ξ * sin θ) semicircle :=
  h.data.mono fun _ hξ i hi => (hξ.integrable i hi).1

lemma Spectrum.norm [SFinite ν] (h : Spectrum ν n R f g)
    {H x : ℝ} (hn : 0 < (n:ℝ)) (hg : Geometry R H x) {w : Weights} (hw : w.valid)
    (hc : ∀ θ ∈ Icc (0:ℝ) π, controls (w.count R H x θ)
      (rankSize ν n (g θ) / √n - |w.offset R H x θ|)) :
    IntervalIntegrable (fun θ => rankSize ν n (g θ)*sin θ) volume 0 π := by
  let M := 21*R^2/H*w.mass
  have hd := hg.dominates hw (M := M) le_rfl _ hc
  have hs : Continuous (fun θ => (R^3 * |w.signed (x/R) (H*R) θ| +
      (log M + 16)*sin θ)*√n) :=
    ((continuous_const.mul (Weights.continuous hw
      ⟨mul_nonneg hg.step.le hg.radius.le,hg.small⟩ _).abs).add
      (continuous_const.mul continuous_sin)).mul continuous_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  apply (hs.intervalIntegrable (μ := volume) 0 π).1.mono'
    ((h.measurable.mul continuous_sin.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := π))] with θ hθ
  have ht := Ioc_subset_Icc_self hθ
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (rankSize_nonneg _ _ _) (sin_nonneg_of_mem_Icc ht))]
  have hi := hd θ ht
  rw [div_mul_eq_mul_div] at hi
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp hi

private lemma pair_integrable {θ : ℝ} (hf : ∀ i < n, MemLp (f i) 2 ν)
    (hg : ∀ i < n, MemLp (g θ i) 2 ν) : Integrable (fun ξ => pairing n f g ξ θ) ν := by
  apply Integrable.mul_const
  exact integrable_finsetSum _ fun i hi =>
    (hf i (Finset.mem_range.mp hi)).integrable_mul (hg i (Finset.mem_range.mp hi))

private lemma pair_bound {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π)
    (hf : ∀ i < n, MemLp (f i) 2 ν) (hg : ∀ i < n, MemLp (g θ i) 2 ν) :
    (∫ ξ, ‖pairing n f g ξ θ‖ ∂ν) ≤ rankSize ν n f * (rankSize ν n (g θ) * sin θ) := by
  have hf' : ∀ i < n, MemLp (fun ξ => |f i ξ|) 2 ν := fun i hi => (hf i hi).abs
  have hg' : ∀ i < n, MemLp (fun ξ => |g θ i ξ|) 2 ν := fun i hi => (hg i hi).abs
  have hb := ranks_cauchy hf' hg'
  have ha : Integrable (fun ξ => ∑ i ∈ Finset.range n, |f i ξ| * |g θ i ξ|) ν :=
    integrable_finsetSum _ fun i hi =>
      (hf' i (Finset.mem_range.mp hi)).integrable_mul (hg' i (Finset.mem_range.mp hi))
  refine (integral_mono (pair_integrable hf hg).norm (ha.mul_const (sin θ)) ?_).trans ?_
  · intro ξ
    simp only [pairing]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sin_nonneg_of_mem_Icc ht)]
    apply mul_le_mul_of_nonneg_right _ (sin_nonneg_of_mem_Icc ht)
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun i => f i ξ * g θ i ξ) (Finset.range n)
  rw [integral_mul_const,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sin_nonneg_of_mem_Icc ht)
  simpa only [rankSize,sq_abs] using hb

lemma Spectrum.mixed [SFinite ν] (h : Spectrum ν n R f g)
    (hi : IntervalIntegrable (fun θ => rankSize ν n (g θ) * sin θ) volume 0 π) :
    Integrable (Function.uncurry (pairing n f g)) (ν.prod semicircle) := by
  have hm : AEStronglyMeasurable (Function.uncurry (pairing n f g)) (ν.prod semicircle) := by
    have hs := Finset.aestronglyMeasurable_sum (μ := ν.prod semicircle)
      (f := fun i x => f i x.1 * g x.2 i x.1) (Finset.range n) (fun i hj =>
        ((h.derivative i (Finset.mem_range.mp hj)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (h.joint i (Finset.mem_range.mp hj)).aestronglyMeasurable)
    have hk := hs.mul ((continuous_sin.measurable.comp measurable_snd).aestronglyMeasurable)
    convert hk using 1
    funext p
    simp [Function.uncurry,pairing,Finset.sum_apply]
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := π))] with θ hθ
    exact pair_integrable h.derivative (h.boundary _ (Ioc_subset_Icc_self hθ))
  have hi' : Integrable (fun θ => rankSize ν n (g θ) * sin θ) semicircle := hi.1
  apply (hi'.const_mul (rankSize ν n f)).mono' hm.norm.prod_swap.integral_prod_right'
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := π))] with θ hθ
  have ht := Ioc_subset_Icc_self hθ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact pair_bound ht h.derivative (h.boundary _ ht)

/-- Integrability and exterior rank data for the random derivative and
boundary logarithms. The sample space is independent of the cut. -/
structure Readout (ν : Measure Ξ) (n : ℕ) (R : ℝ)
    (f : ℕ → Ξ → ℝ) (g : ℝ → ℕ → Ξ → ℝ) : Prop where
  derivative : ∀ i < n, MemLp (f i) 2 ν
  boundary : ∀ θ ∈ Icc (0:ℝ) π, ∀ i < n, MemLp (g θ i) 2 ν
  arcs : ∀ᵐ ξ ∂ν, ∀ i < n, Integrable (fun θ => g θ i ξ * sin θ) semicircle
  mixed : Integrable (Function.uncurry (pairing n f g)) (ν.prod semicircle)
  norm : IntervalIntegrable (fun θ => rankSize ν n (g θ) * sin θ) volume 0 π
  majorant : ∀ᵐ ξ ∂ν, RankMajorant n R (fun i => f i ξ) (fun θ i => g θ i ξ)

lemma Readout.average (h : Readout ν n R f g) :
    rankSize ν n f^2 ≤ 2/(π*R) * ∫ ξ, ∫ θ, pairing n f g ξ θ ∂semicircle ∂ν := by
  have hi (i : ℕ) (hi₀ : i ∈ Finset.range n) :
      Integrable (fun ξ => f i ξ^2) ν := (h.derivative i (Finset.mem_range.mp hi₀)).integrable_sq
  rw [rankSize_sq,← integral_finsetSum _ hi,← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ hi)
    (h.mixed.integral_prod_left.const_mul _) ((h.majorant.and h.arcs).mono
      fun ξ hx => hx.1.pair hx.2)

lemma Readout.pairing_bound [SFinite ν] (h : Readout ν n R f g) :
    (∫ ξ, ∫ θ, pairing n f g ξ θ ∂semicircle ∂ν) ≤
    rankSize ν n f * (∫ θ in (0:ℝ)..π, rankSize ν n (g θ)*sin θ) := by
  rw [integral_integral_swap h.mixed,intervalIntegral.integral_of_le pi_pos.le,← integral_const_mul]
  have hi : Integrable (fun θ => rankSize ν n (g θ) * sin θ) semicircle := h.norm.1
  apply integral_mono_ae h.mixed.integral_prod_right (hi.const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=π))] with θ hθ
  have ht := Ioc_subset_Icc_self hθ
  simp only [Function.uncurry_apply_pair,pairing,integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ranks_cauchy h.derivative (h.boundary θ ht))
    (Real.sin_nonneg_of_mem_Icc ht)

theorem Readout.disk [SFinite ν] (h : Readout ν n R f g) (hr : 0 < R) :
    rankSize ν n f ≤ 2/(π*R) * ∫ θ in (0:ℝ)..π, rankSize ν n (g θ)*sin θ := by
  have hp := rankSize_nonneg ν n f
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le
      (fun θ hθ => mul_nonneg (rankSize_nonneg _ _ _) (Real.sin_nonneg_of_mem_Icc hθ)))
  have h₁ := h.average.trans (mul_le_mul_of_nonneg_left h.pairing_bound (by positivity))
  rw [sq, mul_left_comm] at h₁
  exact le_of_mul_le_mul_left h₁ he

end Kpz.Profile.UniformColour.Certificate.Angular
