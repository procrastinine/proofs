import Kpz.Profile.WaveTodaDefect

/-!
# The boundary defect has zero mean before taking the limit

The equal-point mixed formula gives a zero mean at each scale.
At three or more colours the almost sure limit is strictly positive
on a nonzero momentum fibre. Hence negative values become rare,
although their absolute contribution to the mean stays positive.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

variable {d : ℕ}

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma summable_dyadic (C : ℝ) (m : ℕ) :
    Summable fun n : ℕ => C * (1/2:ℝ)^n * Real.log (2/(1/2:ℝ)^n)^m := by
  have hs := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one m (r := (1/2:ℝ)) (by norm_num))
  refine (hs.mul_left (2*C*Real.log 2^m)).congr ?_
  intro n
  rw [show (2:ℝ)/(1/2)^n = 2^(n+1) by rw [div_pow,pow_succ,one_pow]; field_simp,
    Real.log_pow,mul_pow,pow_succ]
  ring

lemma dyadic_ae {f : ℕ → Ω → ℂ} {g : Ω → ℂ} (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hb : ∀ n, ∫⁻ ω, ‖f n ω - g ω‖ₑ ∂μ ≤
      ENNReal.ofReal (C * (1/2:ℝ)^n * Real.log (2/(1/2:ℝ)^n)^m)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  have hm (n) : Measurable (fun ω => ‖f n ω - g ω‖ₑ) := ((hf n).sub hg).eNorm
  have hn (n : ℕ) : 0 ≤ C * (1/2:ℝ)^n * Real.log (2/(1/2:ℝ)^n)^m := by
    have hl : 0 ≤ Real.log (2/(1/2:ℝ)^n) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr
        ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)))
    positivity
  have hi : (∫⁻ ω, ∑' n, ‖f n ω - g ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine ne_of_lt ((tsum_le_tsum hb).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg hn (summable_dyadic C m)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hi] with ω hω
  exact tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)

/-- On a countable collection of displacements, the single-row bound on
each band implies a simultaneous almost sure boundary value. No uniform
control of the constants over the bands or displacements is needed. -/
theorem defect_dyadic {β : Type*} [Countable β] (hd : 2 ≤ d)
    (p : β → Ω → ℝ) (c : β → ℕ → Ω → Plane d → ℂ)
    (bands : β → ℕ → Set Ω) (he : ∀ b, (⋃ k, bands b k) = Set.univ)
    (hp : ∀ b, Measurable (p b)) (hm : ∀ b n i, Measurable fun ω => c b n ω i)
    (hu : ∀ b n, ∀ᵐ ω ∂μ, ∀ i, ‖1-c b n ω i‖ = 1)
    (hb : ∀ b i k, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
      ∫⁻ ω in bands b k, ‖(((2*(1/2:ℝ)^n)^2 : ℝ):ℂ)⁻¹ * c b n ω i -
        (-Complex.I * p b ω * (gain i:ℂ))‖ₑ ∂μ ≤
          ENNReal.ofReal (C * (1/2:ℝ)^n * Real.log (2/(1/2:ℝ)^n)^m)) :
    ∀ᵐ ω ∂μ, ∀ b, Tendsto (fun n : ℕ => defect ((1/2:ℝ)^n) (c b n ω)) atTop
      (𝓝 (defectCoefficient d * (p b ω)^2)) := by
  refine ae_all_iff.mpr fun b => ?_
  have hl (i : Plane d) : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => (((2*(1/2:ℝ)^n)^2 : ℝ):ℂ)⁻¹ * c b n ω i) atTop
        (𝓝 (-Complex.I * p b ω * (gain i:ℂ))) := by
    rw [← Measure.restrict_univ (μ := μ),← he b,ae_restrict_iUnion_iff]
    intro k
    obtain ⟨C,m,hC,h⟩ := hb b i k
    exact dyadic_ae (fun n => measurable_const.mul (hm b n i))
      ((measurable_const.mul (hp b).complex_ofReal).mul measurable_const) hC h
  filter_upwards [ae_all_iff.mpr (hu b),ae_all_iff.mpr hl] with ω hω hω'
  exact defect_limit hd (p b ω) (Eventually.of_forall hω) hω'

variable [IsProbabilityMeasure μ]

private lemma norm_sum_square (z : Plane d → ℂ) :
    ‖∑ i, z i‖^2 = ∑ i, ∑ j, (conj (z i) * z j).re := by
  have h := congrArg Complex.re (Complex.conj_mul' (∑ i, z i))
  rw [Finset.sum_comm]
  simpa only [map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,
    ← Complex.ofReal_pow,Complex.ofReal_re] using h.symm

private lemma pair_norm (c z : ℂ) (hc : ‖1-c‖ = 1) (hz : ‖1-z‖ = 1) :
    ‖conj c * z‖ ≤ 4 := by
  have hb (x : ℂ) (hx : ‖1-x‖ = 1) : ‖x‖ ≤ 2 := by
    have he := norm_sub_le (1:ℂ) (1-x)
    rw [sub_sub_cancel,norm_one,hx] at he
    exact he.trans_eq (by norm_num)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul (hb c hc) (hb z hz) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

lemma initial_cancel (hd : 2 ≤ d) {h : ℕ → ℝ}
    (h₀ : ∀ k : Plane d, h (height k) = 1) :
    (2/(d:ℝ))^2 * (∑ i, ∑ j, cross d h i j) -
      2/(d:ℝ) * ∑ i : Plane d, cross d h i i = 0 := by
  let : NeZero (d-1) := ⟨by omega⟩
  have h₁ : h 1 = 1 := by simpa [height] using h₀ 0
  have hs := cross_sum hd h
  rw [h₁] at hs
  simp_rw [cross_initial h₀]
  have hm := cross_mean hd
  simp only [div_eq_mul_inv] at hs hm ⊢
  linarith only [hs,hm]

theorem defect_mean (hd : 2 ≤ d) (ε : ℝ) (c : Ω → Plane d → ℂ)
    (hm : ∀ i, Measurable fun ω => c ω i)
    (hu : ∀ᵐ ω ∂μ, ∀ i, ‖1 - c ω i‖ = 1)
    {h : ℕ → ℝ} {κ : ℂ} (h₀ : ∀ k : Plane d, h (height k) = 1)
    (hc : ∀ i j, (∫ ω, conj (c ω i) * c ω j ∂μ) = (cross d h i j:ℂ) * κ) :
    Integrable (fun ω => defect ε (c ω)) μ ∧ (∫ ω, defect ε (c ω) ∂μ) = 0 := by
  let f := fun i j ω => (conj (c ω i) * c ω j).re
  have hi (i j : Plane d) : Integrable (fun ω => conj (c ω i) * c ω j) μ := by
    refine (integrable_const (4:ℝ)).mono' (((Complex.continuous_conj.measurable.comp (hm i)).mul (hm j)).aestronglyMeasurable) ?_
    exact hu.mono fun ω hω => pair_norm _ _ (hω i) (hω j)
  have hi' (i j : Plane d) : Integrable (f i j) μ := (hi i j).re
  have he (i j : Plane d) : (∫ ω, f i j ω ∂μ) = cross d h i j * κ.re := by
    have hh := integral_re (hi i j)
    rw [hc] at hh
    exact hh.trans (Complex.re_ofReal_mul _ _)
  have hdia : Integrable (fun ω => ∑ i, f i i ω) μ :=
    integrable_finsetSum _ fun i _ => hi' i i
  have hrow (i : Plane d) : Integrable (fun ω => ∑ j, f i j ω) μ :=
    integrable_finsetSum _ fun j _ => hi' i j
  have hall : Integrable (fun ω => ∑ i, ∑ j, f i j ω) μ :=
    integrable_finsetSum _ fun i _ => hrow i
  let g := fun ω => ((2/(d:ℝ))^2 * (∑ i, ∑ j, f i j ω) -
    2/(d:ℝ) * ∑ i, f i i ω) / (2*ε)^4
  have hg : (fun ω => defect ε (c ω)) =ᵐ[μ] g := by
    filter_upwards [hu] with ω hω
    simp only [g,defect,defect_identity _ hω,quadratic,norm_sum_square,f,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
  refine ⟨(((hall.const_mul _).sub (hdia.const_mul _)).div_const _).congr hg.symm,?_⟩
  rw [integral_congr_ae hg]
  unfold g
  rw [integral_div,integral_sub (hall.const_mul _) (hdia.const_mul _),integral_const_mul,
    integral_const_mul,integral_finsetSum _ (fun i _ => hrow i),
    integral_finsetSum _ (fun i _ => hi' i i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi' _ j),he,← Finset.sum_mul]
  rw [← mul_assoc,← mul_assoc,← sub_mul,initial_cancel hd h₀,zero_mul,zero_div]

theorem rare_negative {f : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hi : ∀ n, Integrable (f n) μ) (h₀ : ∀ n, (∫ ω, f n ω ∂μ) = 0)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 c)) :
    Tendsto (fun n => μ.real {ω | f n ω < 0}) atTop (𝓝 0) ∧
      ENNReal.ofReal c ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (-f n ω) ∂μ) atTop := by
  constructor
  · have hm := tendstoInMeasure_of_tendsto_ae (g := fun _ => c)
      (fun n => (hi n).aestronglyMeasurable) ht
    have he := tendstoInMeasure_iff_measureReal_norm.mp hm c hc
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) he
    intro ω hω
    change f n ω < 0 at hω
    change c ≤ ‖f n ω - c‖
    rw [Real.norm_eq_abs]
    linarith only [hω,neg_le_abs (f n ω-c)]
  · have hsign (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) =
        (∫⁻ ω, ENNReal.ofReal (-f n ω) ∂μ) := by
      exact (ENNReal.toReal_eq_toReal_iff' (hi n).lintegral_lt_top.ne
        (hi n).neg.lintegral_lt_top.ne).mp (sub_eq_zero.mp
          ((integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi n)).symm.trans (h₀ n)))
    simp_rw [← hsign]
    refine le_trans ?_ (lintegral_liminf_le' (u := atTop)
      (f := fun n ω => ENNReal.ofReal (f n ω))
      (fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal))
    have hx : (fun ω => liminf (fun n => ENNReal.ofReal (f n ω)) atTop) =ᵐ[μ]
        fun _ => ENNReal.ofReal c :=
      ht.mono fun ω hω => (ENNReal.tendsto_ofReal hω).liminf_eq
    rw [lintegral_congr_ae hx,lintegral_const,measure_univ,mul_one]

theorem defect_loss (hd : 3 ≤ d) (ε : ℕ → ℝ) (c : ℕ → Ω → Plane d → ℂ)
    (hm : ∀ n i, Measurable fun ω => c n ω i)
    (hu : ∀ n, ∀ᵐ ω ∂μ, ∀ i, ‖1-c n ω i‖ = 1)
    {κ : ℕ → ℂ}
    (hc : ∀ n i j, (∫ ω, conj (c n ω i) * c n ω j ∂μ) =
      (cross d (fun _ => 1) i j:ℂ) * κ n)
    {p : ℝ} (hp : p ≠ 0)
    (ht : ∀ i, ∀ᵐ ω ∂μ, Tendsto (fun n => (((2*ε n)^2 : ℝ):ℂ)⁻¹ * c n ω i) atTop
      (𝓝 (-Complex.I * p * (gain i:ℂ)))) :
    Tendsto (fun n => μ.real {ω | defect (ε n) (c n ω) < 0}) atTop (𝓝 0) ∧
      ENNReal.ofReal (defectCoefficient d * p^2) ≤
        liminf (fun n => ∫⁻ ω, ENNReal.ofReal (-defect (ε n) (c n ω)) ∂μ) atTop := by
  have hd' : 2 ≤ d := by omega
  have he (n : ℕ) := defect_mean hd' (ε n) (c n) (hm n) (hu n)
    (h := fun _ => 1) (fun _ => rfl) (hc n)
  refine rare_negative (mul_pos (defect_pos hd) (sq_pos_of_ne_zero hp))
    (fun n => (he n).1) (fun n => (he n).2) ?_
  filter_upwards [ae_all_iff.mpr hu,ae_all_iff.mpr ht] with ω hω hω'
  exact defect_limit hd' p (Eventually.of_forall hω) hω'

end Kpz.Profile.Toda
