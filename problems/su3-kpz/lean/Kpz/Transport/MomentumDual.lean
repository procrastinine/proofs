import Kpz.ZeroMomentum.Swap
import Kpz.Inputs.Spectral

/-! A moment inequality for a contraction commuting with a unitary group. -/
noncomputable section
open MeasureTheory Filter Topology Set Matrix
open scoped InnerProductSpace ENNReal
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics
namespace Kpz.Transport

open Kpz.Inputs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem scalarMeasure_self (P : WOTSpectralMeasure ℝ H) (v : H) :
    P.scalarMeasure v v = (P.diagonalMeasure v).withDensityᵥ (fun _ => (1 : ℂ)) := by
  apply VectorMeasure.ext
  intro B hB
  rw [P.scalarMeasure_apply, P.inner_eq_inner_projection, inner_self_eq_norm_sq_to_K,
    withDensityᵥ_apply (integrable_const _) hB, setIntegral_const]
  simp [Measure.real, P.diagonalMeasure_apply_eq_norm_sq v B hB]

private theorem charFun_group (P : WOTSpectralMeasure ℝ H) (v : H) (t : ℝ) :
    charFun (P.diagonalMeasure v) t = ⟪v, P.expIntegral t v⟫_ℂ := by
  rw [WOTSpectralMeasure.expIntegral, P.boundedIntegral_inner _ _ _ _
    (P.scalarMeasure_isFiniteVariation v v), scalarMeasure_self]
  change charFun (P.diagonalMeasure v) t =
    VectorMeasure.integral _ (WOTSpectralMeasure.expFunction t) (ContinuousLinearMap.mul ℝ ℂ)
  rw [VectorMeasure.integral_mul_withDensityᵥ_one, charFun_apply_real]
  simp [WOTSpectralMeasure.expFunction]

private theorem stone_data {V : ℝ → H →L[ℂ] H} (hV : UGroup V) :
    ∃ P : WOTSpectralMeasure ℝ H, (∀ t v, V t v = P.expIntegral t v) ∧
      SpecRes V (fun B => ContinuousLinearMapWOT.toCLM (P B)) := by
  have unit : ∀ t, V t ∈ unitary (H →L[ℂ] H) := by
    intro t
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hV.adj,
      ← hV.add, ← hV.add, neg_add_cancel, add_neg_cancel, hV.zero]
    exact ⟨rfl, rfl⟩
  let P := stoneReconstructionSpectralMeasure hV.zero hV.add unit hV.cont
  have he (t v) : V t v = P.expIntegral t v :=
    stoneCandidateGenerator_reconstruction hV.zero hV.add unit hV.cont v t
  refine ⟨P,he,?_⟩
  constructor
  · intro B _
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg ContinuousLinearMapWOT.toCLM (P.isStarProjection B).isSelfAdjoint
  · exact congrArg ContinuousLinearMapWOT.toCLM P.univ
  · intro A B hA hB
    exact congrArg ContinuousLinearMapWOT.toCLM (P.comp_eq_of_inter hA hB).symm
  · intro v
    refine ⟨P.diagonalMeasure v,inferInstance,P.diagonalMeasure_apply_eq_norm_sq v,?_⟩
    intro t; rw [he]; exact charFun_group P v t

private theorem variation_le (P : WOTSpectralMeasure ℝ H) {V : ℝ → H →L[ℂ] H}
    (hV : UGroup V) (hP : SpecRes V (fun B => ContinuousLinearMapWOT.toCLM (P B)))
    {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (hc : ∀ t, T*V t=V t*T) (e : H) :
    (P.scalarMeasure e (T e)).variation ≤ P.diagonalMeasure e := by
  apply VectorMeasure.variation_le_of_forall_eNorm_le
  intro B hB
  let Q := ContinuousLinearMapWOT.toCLM (P B)
  have he : Q (T e) = T (Q e) := congrArg (fun A : H →L[ℂ] H => A e) (hP.comm hV hc hB).symm
  have hh : ‖Q (T e)‖ ≤ ‖Q e‖ := by
    rw [he]; exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  rw [P.scalarMeasure_apply, P.diagonalMeasure_apply_eq_norm_sq e B hB, ← ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  change ‖⟪T e,Q e⟫_ℂ‖ ≤ ‖Q e‖^2
  rw [← hP.inner_proj hB]
  calc _ ≤ ‖Q (T e)‖*‖Q e‖ := norm_inner_le_norm _ _
       _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

private def kernelDiff (b t ω : ℝ) : ℂ :=
  1 + (b/t) • (WOTSpectralMeasure.expFunction t ω - 1)

private lemma kernelDiff_norm (b t ω : ℝ) : ‖kernelDiff b t ω‖ ≤ 1+|b| * |ω| := by
  unfold kernelDiff
  apply (norm_add_le _ _).trans
  rw [norm_one, norm_smul, Real.norm_eq_abs, abs_div]
  apply add_le_add_right
  have hh : ‖WOTSpectralMeasure.expFunction t ω-1‖ ≤ |t| * |ω| := by
    simpa only [WOTSpectralMeasure.expFunction, mul_comm Complex.I, Real.norm_eq_abs, abs_mul]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*ω))
  by_cases ht : t=0
  · simp [ht]; positivity
  calc _ ≤ |b|/|t| * (|t| * |ω|) := mul_le_mul_of_nonneg_left hh (by positivity)
       _ = _ := by field_simp

private lemma kernelDiff_tendsto (b ω : ℝ) : Tendsto (fun t => ‖kernelDiff b t ω‖)
    (𝓝[≠] 0) (𝓝 (Real.sqrt (1+b^2*ω^2))) := by
  have hd : HasDerivAt (fun t : ℝ => WOTSpectralMeasure.expFunction t ω) (ω*Complex.I) 0 := by
    have H := (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const (ω*Complex.I)).cexp
    convert H using 1 <;> simp [WOTSpectralMeasure.expFunction, mul_assoc]
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have he : Tendsto (fun t : ℝ => (WOTSpectralMeasure.expFunction t ω-1)/(t:ℂ))
      (𝓝[≠] 0) (𝓝 (ω*Complex.I)) := by
    refine hs.congr fun t => ?_
    rw [slope_def_module]; simp [WOTSpectralMeasure.expFunction, Complex.real_smul, div_eq_inv_mul]
  have h := (tendsto_const_nhds (x:=(1:ℂ))).add (he.const_mul (b:ℂ))
  have heq : ‖(1:ℂ)+b*(ω*Complex.I)‖ = Real.sqrt (1+b^2*ω^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; ring_nf
  rw [← heq]; apply h.norm.congr
  intro t; unfold kernelDiff; congr 1; rw [Complex.real_smul, Complex.ofReal_div]; ring

/-- The dual bound for the zeroth and first spectral moments. The weak derivative is
that of the unitary orbit itself (and hence includes the imaginary unit). -/
theorem operator_moment_dual {V : ℝ → H →L[ℂ] H} (hV : UGroup V) (e : H) {T : H →L[ℂ] H}
    (hT : ‖T‖ ≤ 1) (hcomm : ∀ t, T*V t = V t*T) {g : ℂ}
    (hder : Tendsto (fun t : ℝ => ⟪T e,V t e-e⟫_ℂ/(t:ℂ)) (𝓝[≠] 0) (𝓝 g))
    {S : Measure ℝ} [IsFiniteMeasure S] (hS : ∀ t, charFun S t = ⟪e,V t e⟫_ℂ)
    (hi : Integrable abs S) (b : ℝ) :
    (⟪T e,e⟫_ℂ + b*g).re ≤ ∫ ω, Real.sqrt (1+b^2*ω^2) ∂S := by
  obtain ⟨P,he,hP⟩ := stone_data hV
  have hμ : P.diagonalMeasure e = S := Measure.ext_of_charFun (funext fun t => by
    rw [hS,he,charFun_group])
  let σ := P.scalarMeasure e (T e)
  have hσ : σ.variation ≤ S := (variation_le P hV hP hT hcomm e).trans_eq hμ
  letI := P.scalarMeasure_isFiniteVariation e (T e)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hchar (t : ℝ) : VectorMeasure.integral σ (WOTSpectralMeasure.expFunction t) B =
      ⟪T e,V t e⟫_ℂ := by
    rw [he, WOTSpectralMeasure.expIntegral, P.boundedIntegral_inner _ _ _ _ (P.scalarMeasure_isFiniteVariation _ _)]
    rfl
  have hmass : σ univ = ⟪T e,e⟫_ℂ := by
    dsimp [σ]; rw [P.scalarMeasure_apply,P.univ]; rfl
  have hint : Integrable (fun ω => 1+|b| * |ω|) S := (integrable_const 1).add (hi.const_mul _)
  have hineq (t : ℝ) : (⟪T e,e⟫_ℂ + b*(⟪T e,V t e-e⟫_ℂ/(t:ℂ))).re ≤
      ∫ ω, ‖kernelDiff b t ω‖ ∂S := by
    have hf : σ.Integrable (WOTSpectralMeasure.expFunction t) :=
      (integrable_const (1:ℝ)).mono' (WOTSpectralMeasure.expFunction_measurable _).aestronglyMeasurable
        (ae_of_all _ fun ω => (WOTSpectralMeasure.expFunction_modulus t ω).le)
    have h1 : σ.Integrable (fun _ => (1:ℂ)) := integrable_const _
    have hdiff : VectorMeasure.integral σ (kernelDiff b t) B = ⟪T e,e⟫_ℂ + b*(⟪T e,V t e-e⟫_ℂ/(t:ℂ)) := by
      unfold kernelDiff
      have hd : σ.Integrable (fun ω => (b/t) • (WOTSpectralMeasure.expFunction t ω - 1)) := (hf.sub h1).smul (b/t)
      rw [VectorMeasure.integral_fun_add h1 hd, VectorMeasure.integral_fun_smul,
        VectorMeasure.integral_fun_sub hf h1, VectorMeasure.integral_const, hchar, hmass]
      dsimp [B]; rw [Complex.ofReal_div, inner_sub_right]; ring
    rw [← hdiff]
    have hlim : Integrable (fun ω => ‖kernelDiff b t ω‖) S :=
      hint.mono' (by unfold kernelDiff WOTSpectralMeasure.expFunction; fun_prop)
        (ae_of_all _ fun ω => by simpa using kernelDiff_norm b t ω)
    calc _ ≤ ‖VectorMeasure.integral σ (kernelDiff b t) B‖ := Complex.re_le_norm _
         _ ≤ ‖B‖*∫ ω, ‖kernelDiff b t ω‖ ∂σ.variation := VectorMeasure.norm_integral_le_integral_norm
         _ ≤ ∫ ω, ‖kernelDiff b t ω‖ ∂σ.variation := mul_le_of_le_one_left
              (integral_nonneg fun _ => norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ..)
         _ ≤ _ := integral_mono_measure hσ (ae_of_all _ fun _ => norm_nonneg _) hlim
  have hlim : Tendsto (fun t => ∫ ω, ‖kernelDiff b t ω‖ ∂S) (𝓝[≠] 0)
      (𝓝 (∫ ω, Real.sqrt (1+b^2*ω^2) ∂S)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => 1+|b| * |ω|)
    · exact .of_forall fun t => by unfold kernelDiff WOTSpectralMeasure.expFunction; fun_prop
    · exact .of_forall fun t => ae_of_all _ fun ω => by simpa using kernelDiff_norm b t ω
    · exact hint
    · exact ae_of_all _ (kernelDiff_tendsto b)
  have lhs := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=⟪T e,e⟫_ℂ)).add (hder.const_mul (b:ℂ)))
  exact le_of_tendsto_of_tendsto lhs hlim (.of_forall hineq)

end Kpz.Transport
