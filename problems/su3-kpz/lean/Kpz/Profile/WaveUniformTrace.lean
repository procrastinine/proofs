module

public import Kpz.Profile.WaveUniformFactors
public import Kpz.Profile.WaveUniformMatrix
public import Kpz.Profile.WaveUniformSitesLaw

/-!
# A cut measured by a random holomorphic matrix

Each sample gives a determinant-one matrix function and its
derivative in the original spectral coordinate. A normalized
trace identity ties this derivative to the cut phase. We derive
the comparison with the angular root mean square logarithmic
stretch from this matrix data.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Matrix

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n : ℕ} {R : ℝ}

def work (B : SquareMatrix n) := (trace (B * B)).re

/-- For a single matrix there is no probabilistic or measurability
assumption beyond the stated holomorphy and boundary conditions.
The same rank comparison applies to a one-point distribution. -/
theorem Holomorphic.disk {W : ℂ → SquareMatrix n} {B : SquareMatrix n}
    (h : Holomorphic W B R) (hr : 0 < R) :
    √(work B) ≤ 2/(π*R) * ∫ θ in (0:ℝ)..π, √(stretchSq (W (Arc.arc θ)))*sin θ := by
  let f := fun (i : ℕ) (_ : Unit) => eigen B i
  let g := fun (θ : ℝ) (i : ℕ) (_ : Unit) => logarithms (W (Arc.arc θ)) i
  have ht := h.data hr
  have ho : Readout (Measure.dirac ()) n R f g := by
    refine ⟨fun i _ => memLp_const _,fun _ _ _ _ => memLp_const _,
      .of_forall fun _ i hi => (ht.integrable i hi).1,?_,?_,
      .of_forall fun _ => h.majorant hr⟩
    · rw [Measure.dirac_prod]
      have he : MeasurableEmbedding (Prod.mk () : ℝ → Unit × ℝ) :=
        MeasurableEmbedding.prodMk_left () MeasurableEmbedding.id
      rw [he.integrable_map_iff]
      have hc : ContinuousOn (fun θ => pairing n f g () θ) (Icc (0:ℝ) π) :=
        (continuousOn_finsetSum (Finset.range n) (f := fun i θ => f i () * g θ i ())
          (fun i hi => continuousOn_const.mul
            (ht.arcs i (Finset.mem_range.mp hi)))).mul continuous_sin.continuousOn
      rw [← uIcc_of_le pi_pos.le] at hc
      exact (hc.intervalIntegrable (μ := volume)).1
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]
    simp only [rankSize,integral_dirac]
    exact (continuousOn_finsetSum (Finset.range n) (f := fun i θ => (g θ i ())^2)
      (fun i hi => (ht.arcs i (Finset.mem_range.mp hi)).pow 2)).sqrt.mul
        continuous_sin.continuousOn
  simpa only [work,stretchSq,eigen_square (h.hermitian hr),rankSize,integral_dirac,f,g]
    using ho.disk hr

def slopes (B : Ξ → SquareMatrix n) (i : ℕ) (ξ : Ξ) := eigen (B ξ) i

def boundaryLogs (W : Ξ → ℂ → SquareMatrix n) (θ : ℝ) (i : ℕ) (ξ : Ξ) :=
  logarithms (W ξ (Arc.arc θ)) i

structure MatrixInput (ν : Measure Ξ) (R : ℝ)
    (B : Ξ → SquareMatrix n) (W : Ξ → ℂ → SquareMatrix n) : Prop where
  derivative : ∀ i j, Measurable (fun ξ => B ξ i j)
  boundary : ∀ i j, Measurable (fun p : Ξ × ℝ => W p.1 (Arc.arc p.2) i j)
  analytic : ∀ᵐ ξ ∂ν, Holomorphic (W ξ) (B ξ) R
  energy : Integrable (fun ξ => work (B ξ)) ν

structure MatrixData (ν : Measure Ξ) (R : ℝ)
    (B : Ξ → SquareMatrix n) (W : Ξ → ℂ → SquareMatrix n) : Prop extends MatrixInput ν R B W where
  arc : ∀ θ ∈ Icc (0:ℝ) π, Integrable (fun ξ => stretchSq (W ξ (Arc.arc θ))) ν

variable {B : Ξ → SquareMatrix n} {W : Ξ → ℂ → SquareMatrix n}

private lemma component {f : ℕ → Ξ → ℝ} {i : ℕ} (hi : i < n)
    (hm : Measurable (f i))
    (hf : Integrable (fun ξ => ∑ j ∈ Finset.range n, (f j ξ)^2) ν) : MemLp (f i) 2 ν := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine hf.mono' ((hm.pow_const 2).aestronglyMeasurable) (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => (f j ξ)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr hi)

lemma MatrixData.joint (h : MatrixData ν R B W) (i : ℕ) :
    Measurable (fun p : Ξ × ℝ => boundaryLogs W p.2 i p.1) :=
  logarithms_measurable (W := fun p : Ξ × ℝ => W p.1 (Arc.arc p.2)) h.boundary i

lemma MatrixData.derivative_moment (h : MatrixData ν R B W) (hr : 0 < R)
    (i : ℕ) (hi : i < n) : MemLp (slopes B i) 2 ν := by
  apply component (f := slopes B) hi (eigen_measurable (W := B) h.derivative i)
  exact h.energy.congr (h.analytic.mono fun ξ hξ => eigen_square (hξ.hermitian hr))

lemma MatrixData.arc_moment (h : MatrixData ν R B W) (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) π)
    (i : ℕ) (hi : i < n) : MemLp (boundaryLogs W θ i) 2 ν := by
  have hm : Measurable (fun x : Ξ => (x,θ)) := measurable_id.prodMk measurable_const
  have ha (a b : Fin n) : Measurable (fun x : Ξ => W x (Arc.arc θ) a b) :=
    (h.boundary a b).comp hm
  have hl : Measurable (boundaryLogs W θ i) :=
    logarithms_measurable (W := fun x => W x (Arc.arc θ)) ha i
  apply component (f := boundaryLogs W θ) hi hl
  exact h.arc θ ht

lemma MatrixData.rank_data (h : MatrixData ν R B W) (hr : 0 < R) :
    ∀ᵐ ξ ∂ν, RankData n R (fun i => slopes B i ξ) (fun θ i => boundaryLogs W θ i ξ) :=
  h.analytic.mono fun _ hξ => hξ.data hr

lemma MatrixData.spectrum (h : MatrixData ν R B W) (hr : 0 < R) :
    Spectrum ν n R (slopes B) (boundaryLogs W) :=
  ⟨h.derivative_moment hr,h.arc_moment,fun i _ => h.joint i,h.rank_data hr⟩

lemma MatrixData.centre_size (h : MatrixData ν R B W) (hr : 0 < R) :
    rankSize ν n (slopes B)^2 = ∫ ξ, work (B ξ) ∂ν := by
  rw [rankSize_sq,← integral_finsetSum _
    (f := fun i ξ => (slopes B i ξ)^2) (fun i hi =>
    ((h.spectrum hr).derivative i (Finset.mem_range.mp hi)).integrable_sq)]
  exact integral_congr_ae (h.analytic.mono fun ξ hξ => (eigen_square (hξ.hermitian hr)).symm)

lemma MatrixData.arc_size (h : MatrixData ν R B W) (hr : 0 < R)
    {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) π) :
    rankSize ν n (boundaryLogs W θ) = size ν (fun ξ => W ξ (Arc.arc θ)) := by
  unfold rankSize
  rw [← integral_finsetSum _ (f := fun i ξ => (boundaryLogs W θ i ξ)^2) (fun i hi =>
    ((h.spectrum hr).boundary θ ht i (Finset.mem_range.mp hi)).integrable_sq)]
  rfl

/-- The energy is normalized by the number of ranks. The two end
changes and eight block contributions are measured on individual
angles, with no dependence on the derivative in these bounds. -/
def ExactCutLaw {Ω : Type*} [MeasurableSpace Ω] (D : Cut Ω) (n : ℕ) : Prop :=
  ∀ H R b x, Geometry R H x → H ≤ 1/10^9 → ∀ w : Weights, w.valid →
    (∀ θ ∈ Icc (0:ℝ) π, w.count R H x θ ≤ (n:ℝ)/100) →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : ProbabilityMeasure Ξ)
       (B : Ξ → SquareMatrix n) (W : Ξ → ℂ → SquareMatrix n),
      MatrixInput (ν : Measure Ξ) R B W ∧
      (∫ ξ, work (B ξ) ∂(ν : Measure Ξ)) / n =
        (1-((n:ℝ)^2)⁻¹) * lpNorm (1-w.combination D b H x) 2 D.ν ^ 2 ∧
      (∀ θ ∈ Icc (0:ℝ) π, Factored (ν : Measure Ξ) (fun ξ => W ξ (Arc.arc θ))
        (w.count R H x θ) (w.offset R H x θ))

/-- Only the derivative energy has to have the specified value in
the limit. The probability spaces may vary with the accuracy, and
the drift on the arc may differ from its target by up to one. -/
def CutLaw {Ω : Type*} [MeasurableSpace Ω] (D : Cut Ω) (n : ℕ) : Prop :=
  ∀ H R b x, Geometry R H x → H ≤ 1/10^9 → ∀ w : Weights, w.valid →
    (∀ θ ∈ Icc (0:ℝ) π, w.count R H x θ ≤ (n:ℝ)/100) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : ProbabilityMeasure Ξ)
       (B : Ξ → SquareMatrix n) (W : Ξ → ℂ → SquareMatrix n),
      MatrixInput (ν : Measure Ξ) R B W ∧
      (1-((n:ℝ)^2)⁻¹) * lpNorm (1-w.combination D b H x) 2 D.ν ^ 2 ≤
        (∫ ξ, work (B ξ) ∂(ν : Measure Ξ)) / n + ε ∧
      (∀ θ ∈ Icc (0:ℝ) π, ∃ a : ℝ, |a| ≤ |w.offset R H x θ| + 1 ∧
        Factored (ν : Measure Ξ) (fun ξ => W ξ (Arc.arc θ)) (w.count R H x θ) a)

theorem ExactCutLaw.approximate {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    (h : ExactCutLaw D n) : CutLaw D n := by
  intro H R b x hg hh w hw hm ε hε
  obtain ⟨Ξ,inst,ν,B,W,h₀,he,hb⟩ := h H R b x hg hh w hw hm
  exact ⟨Ξ,inst,ν,B,W,h₀,he.symm.le.trans (le_add_of_nonneg_right hε.le),
    fun θ hθ => ⟨_,le_add_of_nonneg_right zero_le_one,hb θ hθ⟩⟩

/-- To construct a cut it suffices to approximate its normalized
trace energy. The matrices may be defined on different spaces at
each stage. No joint convergence, either in angle or across sizes,
is needed. -/
theorem CutLaw.of_sequence {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} (hn : 0 < n)
    (h : ∀ H R b x, Geometry R H x → H ≤ 1/10^9 → ∀ w : Weights, w.valid →
      (∀ θ ∈ Icc (0:ℝ) π, w.count R H x θ ≤ (n:ℝ)/100) →
      ∃ (Ξ : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ξ j)) (ν : ∀ j, ProbabilityMeasure (Ξ j))
        (B : ∀ j, Ξ j → SquareMatrix n) (W : ∀ j, Ξ j → ℂ → SquareMatrix n),
        Filter.Tendsto (fun j => (∫ ξ, work (B j ξ) ∂(ν j : Measure (Ξ j))) / n)
          Filter.atTop (nhds ((1-((n:ℝ)^2)⁻¹) * lpNorm (1-w.combination D b H x) 2 D.ν ^ 2)) ∧
        ∀ᶠ j in Filter.atTop, MatrixInput (ν j : Measure (Ξ j)) R (B j) (W j) ∧
          ∀ θ ∈ Icc (0:ℝ) π, ∃ a : ℝ, |a| ≤ |w.offset R H x θ| + 1 ∧
            Transport (ν j : Measure (Ξ j)) (fun ξ => W j ξ (Arc.arc θ)) (w.count R H x θ) a) :
    CutLaw D n := by
  intro H R b x hg hh w hw hm ε hε
  obtain ⟨Ξ,inst,ν,B,W,h₀,hs⟩ := h H R b x hg hh w hw hm
  obtain ⟨j,hj,hb⟩ := ((h₀.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).and hs).exists
  refine ⟨Ξ j,inst j,ν j,B j,W j,hb.1,sub_le_iff_le_add.mp hj.le,?_⟩
  intro θ hθ
  obtain ⟨a,ha,ht⟩ := hb.2 θ hθ
  exact ⟨a,ha,ht.factored hn (hm θ hθ)⟩

open RankOne in
theorem MatrixInput.of_lines [IsProbabilityMeasure ν] {m : ℕ} (hn : 0 < n)
    (v : Lines ν n m) (z : Fin m → Argument R) :
    MatrixInput ν R (fun ξ => source z (v.ray ξ)) (fun ξ => row z (v.ray ξ)) :=
  ⟨v.source_measurable z,v.row_measurable z,v.unit.mono fun _ hu => row_analytic hn z hu,
    v.source_integrable z hn⟩

open RankOne in
/-- It suffices to approximate the phase cost by pairwise overlaps
of finite lists of random unit vectors. The hypothesis on the arc
involves only changes of basis and centred quotient maps of finite
matrices. -/
theorem CutLaw.of_lines {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} (hn : 0 < n)
    (h : ∀ H R b x, Geometry R H x → H ≤ 1/10^9 → ∀ w : Weights, w.valid →
      (∀ θ ∈ Icc (0:ℝ) π, w.count R H x θ ≤ (n:ℝ)/100) →
      ∃ (Ξ : ℕ → Type) (_ : ∀ j, MeasurableSpace (Ξ j)) (ν : ∀ j, ProbabilityMeasure (Ξ j))
        (m : ℕ → ℕ) (v : ∀ j, Lines (ν j : Measure (Ξ j)) n (m j))
        (z : ∀ j, Fin (m j) → Argument R),
        Filter.Tendsto (fun j => (v j).covariance (z j) / n)
          Filter.atTop (nhds ((1-((n:ℝ)^2)⁻¹) * lpNorm (1-w.combination D b H x) 2 D.ν ^ 2)) ∧
        ∀ᶠ j in Filter.atTop, ∀ θ ∈ Icc (0:ℝ) π, ∃ a : ℝ, |a| ≤ |w.offset R H x θ| + 1 ∧
          Transport (ν j : Measure (Ξ j)) (fun ξ => row (z j) ((v j).ray ξ) (Arc.arc θ))
            (w.count R H x θ) a) :
    CutLaw D n := by
  apply CutLaw.of_sequence hn
  intro H R b x hg hh w hw hm
  obtain ⟨Ξ,inst,ν,m,v,z,h₀,hs⟩ := h H R b x hg hh w hw hm
  refine ⟨Ξ,inst,ν,fun j ξ => source (z j) ((v j).ray ξ),fun j ξ => row (z j) ((v j).ray ξ),
    ?_,hs.mono fun j hj => ⟨MatrixInput.of_lines hn (v j) (z j),hj⟩⟩
  simpa only [work,Lines.trace_identity _ _ hn] using! h₀

private lemma derivative_lower {s u e y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (he : 0 < e)
    (h : s * u ^ 2 ≤ y ^ 2 + s * e ^ 2) : √s * (u - e) ≤ y := by
  rcases le_total u e with hu|hu
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg s) (sub_nonpos.mpr hu)).trans hy
  rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hu)) hy,
    mul_pow,Real.sq_sqrt hs.le]
  linarith only [h,mul_le_mul_of_nonneg_left hu (show 0 ≤ s*e by positivity)]

theorem CutLaw.disk {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    (h : CutLaw D n) (hn : Large (n:ℝ)) : DiskLaw D n := by
  intro H R b x hg hh w hw hm ε hε
  have hn' : 0 < √(1-((n:ℝ)^2)⁻¹) := by
    have hm' : (1:ℝ) < (n:ℝ)^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hn.ten 2]
    exact Real.sqrt_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm'))
  obtain ⟨Ξ,inst,ν,B,W,h₀,he,hb⟩ :=
    h H R b x hg hh w hw hm ((1-((n:ℝ)^2)⁻¹)*ε^2)
      (mul_pos (Real.sqrt_pos.mp hn') (sq_pos_of_pos hε))
  have hl (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) π) :
      Integrable (fun ξ => stretchSq (W ξ (Arc.arc θ))) (ν : Measure Ξ) ∧
      controls (w.count R H x θ)
        (size (ν : Measure Ξ) (fun ξ => W ξ (Arc.arc θ)) / √n - |w.offset R H x θ|) := by
    obtain ⟨a,ha,hb⟩ := hb θ ht
    obtain ⟨hi,hc⟩ := hb.cost (by
      have hp : Measurable (fun ξ : Ξ => (ξ,θ)) := measurable_id.prodMk measurable_const
      exact fun i j => (h₀.boundary i j).comp hp)
    exact ⟨hi,_,hc,by linarith only [ha]⟩
  have hd : MatrixData (ν : Measure Ξ) R B W := ⟨h₀,fun θ ht => (hl θ ht).1⟩
  let f := slopes B
  let g := boundaryLogs W
  have hs := hd.spectrum hg.radius
  have hc (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) π) : controls (w.count R H x θ)
      (rankSize (ν : Measure Ξ) n (g θ) / √n - |w.offset R H x θ|) := by
    unfold g
    rw [hd.arc_size hg.radius ht]
    exact (hl θ ht).2
  rw [← hd.centre_size hg.radius] at he
  have hi := hs.norm hn.positive hg hw hc
  have ht : Readout (ν : Measure Ξ) n R f g :=
    ⟨hs.derivative,hs.boundary,hs.arcs,hs.mixed hi,hi,hs.data.mono fun _ hξ => hξ.majorant hg.radius⟩
  refine ⟨fun θ => rankSize (ν : Measure Ξ) n (g θ) / √n,?_,hc,?_⟩
  · simpa only [div_mul_eq_mul_div] using ht.norm.div_const (√n)
  have hp := hn.positive
  have hr := hg.radius
  have hs := derivative_lower (Real.sqrt_pos.mp hn')
    (div_nonneg (rankSize_nonneg _ _ _) (Real.sqrt_nonneg n)) hε
    (u := lpNorm (1-w.combination D b H x) 2 D.ν) (by
      rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
      exact he)
  simp only [div_mul_eq_mul_div,intervalIntegral.integral_div]
  apply le_of_mul_le_mul_left _ hn'
  refine hs.trans ?_
  refine (div_le_div_of_nonneg_right (ht.disk hr) (Real.sqrt_nonneg _)).trans_eq ?_
  generalize √(1-((n:ℝ)^2)⁻¹) = r at hn' ⊢
  field_simp

end Kpz.Profile.UniformColour.Certificate.Angular
