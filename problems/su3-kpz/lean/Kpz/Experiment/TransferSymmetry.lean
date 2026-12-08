import Kpz.Experiment.TransferLaw
import Kpz.Experiment.MeasurementSymmetry

/-! Sign symmetry of the infinite-chain transfer and of its possible rescaled limits. -/
noncomputable section
open MeasureTheory Filter Set Metric Matrix
open scoped Topology ENNReal InnerProductSpace
namespace Kpz.Experiment

/-- Reflection symmetry about c, including the choice c = 0 appropriate to the transfer. -/
def SymmetricAbout (μ : Measure ℝ) (c : ℝ) : Prop := μ.map (fun x => 2*c-x) = μ

private lemma charFun_reflection (μ : Measure ℝ) (c u : ℝ) :
    charFun (μ.map (fun x => 2*c-x)) u = charFun μ (-u) * Complex.exp (((2*c*u:ℝ):ℂ)*Complex.I) := by
  have h : (fun x : ℝ => 2*c-x) = ((·+2*c) ∘ ((-1:ℝ) • ·)) := by funext x; simp; ring
  rw [h,← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x+2*c))
      (by fun_prop : Measurable (fun x : ℝ => (-1:ℝ) • x)),charFun_map_add_const,charFun_map_smul]
  simp [real_inner_comm, mul_comm]

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem transferLaw_symmetric (hH : qᴴ=q) (h0 : q≠0) (htr : q.trace=0) (t : ℝ) (ht : 0 ≤ t) :
    ((transferLaw hH h0 htr t ht : ProbabilityMeasure ℝ) : Measure ℝ).map Neg.neg = transferLaw hH h0 htr t ht := by
  let μ := fun n => finiteTransferProb hH n t
  have hν := finiteTransfer_tendsto hH h0 htr t ht
  apply Measure.ext_of_charFun
  funext u
  have refl' : Neg.neg = (fun x : ℝ => 2*0-x) := by funext; simp
  rw [refl', charFun_reflection]; simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  have lim := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν
  exact tendsto_nhds_unique ((lim (-u)).congr (fun n => (finiteTransferLaw_charFun_even hH n t u).symm)) (lim u)

private lemma bounded_centers {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {c : ℕ → ℝ} (hc : ∀ n, SymmetricAbout (μ n) (c n)) (hν : Tendsto μ atTop (𝓝 ν)) :
    ∃ R : ℝ, ∀ n, c n ∈ Icc (-R) R := by
  have H := isTightMeasureSet_of_tendsto_charFun (μ:=fun n => (μ n : Measure ℝ))
    (f:=charFun (ν:Measure ℝ)) (by fun_prop) (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν)
  obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp H (1/4) (by norm_num)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  have bound {x : ℝ} (hx : x ∈ K) : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
  refine ⟨R,fun n => ?_⟩
  by_contra hn
  have hpre : K ⊆ (fun x : ℝ => 2*c n-x) ⁻¹' Kᶜ := by
    intro x hx hx'
    have b := abs_le.mp (bound hx)
    have b' := abs_le.mp (bound (x:=2*c n-x) hx')
    exact hn ⟨by linarith,by linarith⟩
  have hsmall := h _ (mem_range_self n)
  have hs : (μ n : Measure ℝ) K ≤ 1/4 := by
    have eq := congrArg (fun M : Measure ℝ => M Kᶜ) (hc n)
    change ((μ n : Measure ℝ).map (fun x => 2*c n-x)) Kᶜ = _ at eq
    rw [Measure.map_apply (by fun_prop) hK.isClosed.measurableSet.compl] at eq
    exact ((measure_mono hpre).trans_eq eq).trans hsmall
  have hu : (1:ℝ≥0∞) ≤ 1/4+1/4 := by
    calc _ = (μ n : Measure ℝ) (K ∪ Kᶜ) := by simp
         _ ≤ _ := (measure_union_le _ _).trans (add_le_add hs hsmall)
  have hreal := ENNReal.toReal_mono (by finiteness) hu
  norm_num [ENNReal.toReal_add,ENNReal.toReal_div] at hreal

/-- Even if the centering and scale depend on the observation, every weak limit of
laws having a reflection center has a reflection center. -/
theorem symmetric_weak_limit {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {c : ℕ → ℝ} (hc : ∀ n, SymmetricAbout (μ n) (c n)) (hν : Tendsto μ atTop (𝓝 ν)) :
    ∃ a : ℝ, SymmetricAbout ν a := by
  obtain ⟨R,hR⟩ := bounded_centers hc hν
  obtain ⟨a,_,j,hj,ha⟩ := isCompact_Icc.tendsto_subseq hR
  refine ⟨a,Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [charFun_reflection]
  have hμ := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν
  have hExp : Continuous (fun z : ℝ => Complex.exp (((2*z*u:ℝ):ℂ)*Complex.I)) := by fun_prop
  have H := ((hμ (-u)).comp hj.tendsto_atTop).mul ((hExp.tendsto a).comp ha)
  apply tendsto_nhds_unique (H.congr (fun n => ?_)) ((hμ u).comp hj.tendsto_atTop)
  simpa only [Function.comp_apply, ← charFun_reflection] using
    congrArg (fun m : Measure ℝ => charFun m u) (hc (j n))

/-- Arbitrary deterministic affine rescalings of a symmetric law inherit a center. -/
lemma affine_transfer_center (μ : Measure ℝ) (hs : μ.map Neg.neg = μ) (a b : ℝ) :
    SymmetricAbout (μ.map (fun j => (j-b)/a)) (-b/a) := by
  let f (j : ℝ) := (j-b)/a
  have eq : ((fun x : ℝ => 2*(-b/a)-x) ∘ f) = f ∘ Neg.neg := by funext; dsimp [f]; ring
  unfold SymmetricAbout
  change (μ.map f).map (fun x => 2*(-b/a)-x) = μ.map f
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [Measure.map_map (by fun_prop) hf,eq,← Measure.map_map hf measurable_neg,hs]

/-- This applies to every choice of normalization and to every asymmetric candidate law. -/
theorem transfer_rescaling_limit {μ : ℕ → ProbabilityMeasure ℝ} (hs : ∀ n, (μ n : Measure ℝ).map Neg.neg = μ n)
    (a b : ℕ → ℝ) {ν : ProbabilityMeasure ℝ}
    (hν : Tendsto (fun n => (μ n).map (fun j => (j-b n)/a n)) atTop (𝓝 ν)) :
    ∃ c : ℝ, SymmetricAbout ν c :=
  symmetric_weak_limit (μ:=fun n => (μ n).map (fun j => (j-b n)/a n))
    (fun n => affine_transfer_center _ (hs n) (a n) (b n)) hν

end Kpz.Experiment
