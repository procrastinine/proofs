import Kpz.Profile.WaveUniformDeparture
import Kpz.Profile.WaveUniformHeight

/-!
# The covariance at positive and zero lengths

The finite arrays approximate the two prescribed signals in the
same second norm. Their exact trace identity therefore identifies
the limit of the corner covariance without a distributional limit
for the underlying random matrices.
-/

noncomputable section

open MeasureTheory Filter Set Matrix Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {μ : Measure Ω} {n : ℕ} [NeZero n] {Q : SquareMatrix n} {t u : ℝ}

lemma Close.sub {f g a b : Ω → ℂ} {δ ρ : ℝ} (ha : Close μ f a δ) (hb : Close μ g b ρ) :
    Close μ (f-g) (a-b) (δ+ρ) := by
  constructor <;> rw [show f-g-(a-b) = f-a-(g-b) by abel]
  · exact ha.finite.sub hb.finite
  exact (lpNorm_sub_le ha.finite (by norm_num)).trans (add_le_add ha.bound hb.bound)

lemma Close.compare {f g : Ω → ℂ} {δ : ℝ} (h : Close μ f g δ) (hf : MemLp f 2 μ) :
    MemLp g 2 μ ∧ |lpNorm f 2 μ - lpNorm g 2 μ| ≤ δ := by
  have hg := hf.sub h.finite
  rw [sub_sub_cancel] at hg
  have hv := hp hf hg
  exact ⟨hg,hv.trans h.bound⟩
where
  hp {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      |lpNorm f 2 μ - lpNorm g 2 μ| ≤ lpNorm (f-g) 2 μ := by
    simpa only [zero_sub,lpNorm_neg] using
      lp_variation (f := (0:Ω → ℂ)) (g := f) (k := g) (by simpa using hf.neg) (by simpa using hg.neg)

lemma Classical.compare_clock (h : Classical μ F Q) (hn : 1 < n) (hf : Regular μ F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (P : Board n) {δ : ℝ} {f g : Ω → ℂ}
    (ha : Close μ (signal F P.s P.L) f δ) (hb : Close μ (signal F P.s P.M) g δ) :
    MemLp (f-g) 2 μ ∧
    |lpNorm (signal F P.s P.L - signal F P.s P.M) 2 μ - lpNorm (f-g) 2 μ| ≤ δ+δ ∧
    lpNorm (signal F P.s P.L - signal F P.s P.M) 2 μ ^ 2 =
      duration n P.s P.L + duration n P.s P.M - 2*P.rect.covariance := by
  obtain ⟨hi,he⟩ := h.cost hn hq hz hm P.rect P.injective P.widths
  have hs := (signal_measurable hf.measurable P.s P.L).sub
    (signal_measurable hf.measurable P.s P.M)
  have hm' := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr hi
  obtain ⟨hl,hb⟩ := (ha.sub hb).compare hm'
  exact ⟨hl,hb,(Clock.second_norm hm').trans he⟩

lemma displacement_zero (D : Cut Ω) (b : ℝ) : displacement D b 0 = 1 := by
  ext y
  simp [displacement,phase]

lemma displacement_distance (hm : ∀ b, Measurable (D.p b)) (hs : ScaleLaw D)
    (hc : Clock.UnitCost D) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hi : MemLp (displacement D 0 t - displacement D 1 u) 2 D.ν) :
    lpNorm (displacement D 0 t - displacement D 1 u) 2 D.ν ^ 2 =
      t+u-2*Clock.covariance D t u := by
  rw [Clock.second_norm hi]
  have he := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  rcases ht.eq_or_lt with rfl|ht
  · rw [displacement_zero]
    have h₁ : Clock.covariance D 0 u = 0 := by simp [Clock.covariance,phase]
    rw [h₁]
    rcases hu.eq_or_lt with rfl|hu
    · rw [displacement_zero]
      simp
    simpa only [displacement,Pi.sub_apply,Pi.one_apply,zero_add,mul_zero,sub_zero] using Clock.single hm hs hc 1 hu
  rcases hu.eq_or_lt with rfl|hu
  · rw [displacement_zero]
    have h₁ : Clock.covariance D t 0 = 0 := by simp [Clock.covariance,phase]
    rw [h₁]
    simpa only [displacement,Pi.sub_apply,Pi.one_apply,add_zero,mul_zero,sub_zero,
      norm_sub_rev _ (1:ℂ)] using Clock.single hm hs hc 0 ht
  exact (Clock.overlap hm hs hc ht hu he).symm

theorem Classical.clock (h : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (ho : Origin D F n) (hr : Stationary D F) (hp : ∀ b, Measurable (D.p b))
    (hs : ScaleLaw D) (hc : Clock.UnitCost D) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ P : ℕ → Board n, (∀ j, (P j).Fits 0 1 t u (1/((j:ℝ)+1))) ∧
      Tendsto (fun j => (P j).rect.covariance) atTop (𝓝 (Clock.covariance D t u)) := by
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  choose P hP h₁ h₂ using fun j : ℕ =>
    ho.rectangle hr hp hf 0 1 ht hu (show 0 < δ j by unfold δ; positivity)
  refine ⟨P,hP,?_⟩
  let g (j : ℕ) := signal F (P j).s (P j).L - signal F (P j).s (P j).M
  let f := displacement D 0 t - displacement D 1 u
  have hv j := h.compare_clock hn hf hq hz hm (P j) (h₁ j) (h₂ j)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto (fun j => lpNorm (g j) 2 D.ν) atTop (𝓝 (lpNorm f 2 D.ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun j => δ j + δ j) (fun _ => dist_nonneg) (fun j => ?_) ?_
    · rw [Real.dist_eq]
      exact (hv j).2.1
    simpa using hd.add hd
  have ha := ((tendsto_const_nhds (x := t+u)).sub (hw.pow 2)).div_const 2
  have hl : lpNorm f 2 D.ν ^ 2 = t+u-2*Clock.covariance D t u :=
    displacement_distance hp hs hc ht hu (hv 0).1
  rw [hl,show (t+u-(t+u-2*Clock.covariance D t u))/2 = Clock.covariance D t u by ring] at ha
  apply ha.congr'
  filter_upwards with j
  dsimp only [g]
  rw [(hv j).2.2,(hP j).1,(hP j).2.1]
  ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
