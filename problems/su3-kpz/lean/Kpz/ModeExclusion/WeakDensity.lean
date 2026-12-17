import Kpz.ModeExclusion.ExchangeSum

/-!
# Passing a weak limit through an absolutely continuous change of law

Boundedness in second mean under the new law suffices, even when
its density is only integrable. No integrability exponent larger
than one is needed for the density.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


theorem weak_null {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : ℕ → H} {M : ℝ} (hn : ∀ n, ‖V n‖ ≤ M)
    (hp : ∀ m, Tendsto (fun n => ⟪V n,V m⟫) atTop (𝓝 0)) (Y : H) :
    Tendsto (fun n => ⟪V n,Y⟫) atTop (𝓝 0) := by
  let S : Submodule ℝ H := {
    carrier := {y | Tendsto (fun n => ⟪V n,y⟫) atTop (𝓝 0)}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by
      change Tendsto (fun n => ⟪V n,x⟫) atTop (𝓝 0) at hx
      change Tendsto (fun n => ⟪V n,y⟫) atTop (𝓝 0) at hy
      simpa only [Set.mem_ofPred_eq,inner_add_right,add_zero] using hx.add hy
    smul_mem' := fun c y hy => by
      change Tendsto (fun n => ⟪V n,y⟫) atTop (𝓝 0) at hy
      simpa only [Set.mem_ofPred_eq,real_inner_smul_right,mul_zero] using hy.const_mul c }
  have hc : IsClosed (S:Set H) := by
    change IsClosed {y | Tendsto (fun n => ⟪V n,y⟫) atTop (𝓝 0)}
    simpa only [WeakAt,LinearIsometry.id_apply,inner_zero_left] using
      weak_closed (A:=V) (fun n _ => hn n) (fun _ => LinearIsometry.id (R:=ℝ) (E:=H)) 0
  let : CompleteSpace S := hc.completeSpace_coe
  have hz : S.starProjection Y ∈ S := by
    rw [S.starProjection_apply]
    exact Submodule.coe_mem _
  change Tendsto (fun n => ⟪V n,S.starProjection Y⟫) atTop (𝓝 0) at hz
  refine hz.congr' <| Eventually.of_forall fun n => ?_
  rw [← S.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr
    (show V n ∈ S from hp n)]

lemma tail_measure {ρ : Ω → ℝ} (hr : Measurable ρ) :
    Tendsto (fun n : ℕ => μ.real {ω | n < ρ ω}) atTop (𝓝 0) := by
  let E := fun n : ℕ => {ω | n < ρ ω}
  have hm (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const hr
  have h : Antitone E := fun i j he ω h => lt_of_le_of_lt (by exact_mod_cast he : (i:ℝ) ≤ j) (show (j:ℝ) < ρ ω from h)
  have hz : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hw => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (ρ ω)
    exact hn.not_ge (le_of_lt (Set.mem_iInter.mp hw n))
  have ht := tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet (μ:=μ))
    h ⟨0,measure_ne_top _ _⟩
  rw [hz,measure_empty] at ht
  simpa only [ENNReal.toReal_zero,Measure.real,Function.comp_def,E] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

lemma integral_tail_bound (hx : MemLp X 2 μ) {E : Set Ω} (he : MeasurableSet E) (t : ℝ) :
    t^2 * |(∫ ω, X ω ∂μ) - ∫ ω, Eᶜ.indicator X ω ∂μ| ≤ 2*raw μ X 2 + t^4*μ.real E := by
  have hy := hx.indicator he.compl.nullMeasurableSet
  have h : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Eᶜ.indicator X ω :=
    Eventually.of_forall fun _ h => (Set.indicator_of_mem h _).symm
  have he' : raw μ (Eᶜ.indicator X) 2 ≤ raw μ X 2 := by
    apply integral_mono hy.integrable_sq hx.integrable_sq
    intro ω
    dsimp only
    by_cases hw : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have hp := raw_perturbation (n:=1) he h
    (by simpa only [pow_one] using hx.integrable (by norm_num))
    (by simpa only [pow_one] using hy.integrable (by norm_num)) hx.integrable_sq hy.integrable_sq t
  simp only [mul_one] at hp
  refine le_trans (by simpa only [raw,pow_one] using hp) ?_
  unfold raw at he' ⊢
  linarith only [he']

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {V : ℕ → Ω → ℝ} {M : ℝ}

theorem weak_density (h : μ ≪ ν)
    (hx : ∀ n, MemLp (V n) 2 ν) (hy : ∀ n, MemLp (V n) 2 μ)
    (h₁ : ∀ n, raw ν (V n) 2 ≤ M) (h₂ : ∀ n, raw μ (V n) 2 ≤ M)
    (hp : ∀ m, Tendsto (fun n => ∫ ω, V n ω * V m ω ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, V n ω ∂μ) atTop (𝓝 0) := by
  let W := fun n => (hx n).toLp _
  have hn (n : ℕ) : ‖W n‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq]
    simpa only [W,inner_cast,raw,sq] using h₁ n
  have hw (m) : Tendsto (fun n => ⟪W n,W m⟫) atTop (𝓝 0) := by
    simpa only [W,inner_cast] using hp m
  let ρ := fun ω => (μ.rnDeriv ν ω).toReal
  have hr : Measurable ρ := (μ.measurable_rnDeriv ν).ennreal_toReal
  let E := fun n : ℕ => {ω | n < ρ ω}
  have he (k : ℕ) : MeasurableSet (E k) := measurableSet_lt measurable_const hr
  have hlim (k : ℕ) : Tendsto
      (fun n => ∫ ω, (E k)ᶜ.indicator (V n) ω ∂μ) atTop (𝓝 0) := by
    have hi : MemLp ((E k)ᶜ.indicator ρ) 2 ν := by
      refine MemLp.of_bound (hr.indicator (he k).compl).aestronglyMeasurable k
        (Eventually.of_forall fun ω => ?_)
      by_cases hk : ω ∈ (E k)ᶜ
      · rw [Set.indicator_of_mem hk,Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact not_lt.mp hk
      · rw [Set.indicator_of_notMem hk,norm_zero]
        positivity
    refine (weak_null hn hw (hi.toLp _)).congr' (Eventually.of_forall fun n => ?_)
    dsimp only [W]
    rw [inner_cast,← μ.withDensity_rnDeriv_eq ν h,integral_withDensity_eq_integral_toReal_smul
      (μ.measurable_rnDeriv ν) (μ.rnDeriv_lt_top ν)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    by_cases hk : ω ∈ (E k)ᶜ
    · rw [Set.indicator_of_mem hk,Set.indicator_of_mem hk,smul_eq_mul,mul_comm]
    · rw [Set.indicator_of_notMem hk,Set.indicator_of_notMem hk,smul_zero,mul_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := exists_gt (max 1 (4*M/ε))
  have hp' : 1 < t := (le_max_left _ _).trans_lt ht
  have ht' := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt ht)
  have hlt : 2*M < t^2*(ε/2) := by nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith) hε.le]
  have ht'' := (tail_measure (μ:=μ) hr).const_mul (t^4)
  rw [mul_zero] at ht''
  obtain ⟨k,hk⟩ := (ht''.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
  change t^4 * μ.real (E k) < _ at hk
  filter_upwards [Metric.tendsto_nhds.mp (hlim k) (ε/2) (half_pos hε)] with n hh
  refine (dist_triangle _ (∫ ω, (E k)ᶜ.indicator (V n) ω ∂μ) _).trans_lt (add_lt_of_lt_sub_right ?_)
  rw [Real.dist_eq]
  have ht₀ := integral_tail_bound (hy n) (he k) t
  have hh' : |(∫ ω, V n ω ∂μ) - ∫ ω, (E k)ᶜ.indicator (V n) ω ∂μ| < ε/2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    linarith [h₂ n]
  linarith

end Kpz.ModeExclusion
