import Kpz.ModeExclusion.GaugeMesh
import Kpz.ModeExclusion.GaugeUniformTime
import Kpz.Profile.ScatterGaugeLabels
import Kpz.Profile.ScatterGaugeColours

/-!
# One family of time marks for all Lie directions

For each fixed physical spectrum the cost is the sum of the cut
variances for the finitely many Lie generators. Its mean can be made
arbitrarily small at the requested two times while remaining bounded
on the whole arc.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} [NeZero (d-1)]

variable (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))

def sampled {K : Kernel ℝ Ω} [IsMarkovKernel K] (J : JointRows hS q Q K) (C : Cutoff) (e : Fin m → ℝ) (N s : ℝ)
    (σ : Sample (Point d m)) (w : ℝ × Ω) := sampleProduct (oneFactor J C e N s w) σ

def aggregate (C : Cutoff) (e : Fin m → ℝ) (N s : ℝ) (σ : Sample (Point d m)) :=
  ∑ i, cutVariance N (κ i) (signalPhase (movingTarget (J i) N s))
    (sampled (J i) C e N s σ)

def admissible (C : Cutoff) (e : Fin m → ℝ) (N s : ℝ) (σ : Sample (Point d m)) :=
  ∀ i, Integrable (cutDensity (signalPhase (movingTarget (J i) N s))
    (sampled (J i) C e N s σ)) (brillouin ⊗ₘ κ i)

lemma cut_nonneg (N : ℝ) (μ : Kernel ℝ Ω) (F G : ℝ × Ω → ℂ) :
    0 ≤ cutVariance N μ F G :=
  div_nonneg (integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

omit [NeZero (d-1)] in
lemma aggregate_le (C : Cutoff) (e : Fin m → ℝ) (N s : ℝ) (σ : Sample (Point d m))
    (i : Fin n) :
    cutVariance N (κ i) (signalPhase (movingTarget (J i) N s))
      (sampled (J i) C e N s σ) ≤ aggregate J C e N s σ :=
  Finset.single_le_sum (f:=fun i => cutVariance N (κ i)
      (signalPhase (movingTarget (J i) N s)) (sampled (J i) C e N s σ))
    (fun _ _ => cut_nonneg _ _ _ _) (Finset.mem_univ i)

variable [NeZero m]

lemma aggregate_estimate {D : Fin n → ℝ} (f : Family e η)
    (h : ∀ i, SampleEstimate (J i) C f N s (D i)) :
    Integrable (aggregate J C e N s) (ensemble C d f) ∧
    (∫ σ, aggregate J C e N s σ ∂ensemble C d f) ≤ ∑ i, D i ∧
    ∀ᵐ σ ∂ensemble C d f, 0 ≤ aggregate J C e N s σ ∧ admissible J C e N s σ := by
  let g (i : Fin n) (σ : Sample (Point d m)) := cutVariance N (κ i)
    (signalPhase (movingTarget (J i) N s)) (sampled (J i) C e N s σ)
  have hi (i) : Integrable (g i) (ensemble C d f) := (h i).2.1
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_,?_⟩
  · change (∫ σ, ∑ i, g i σ ∂ensemble C d f) ≤ _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_le_sum fun i _ => (h i).2.2
  filter_upwards [ae_all_iff.mpr (fun i => (h i).1)] with σ hh
  exact ⟨Finset.sum_nonneg (fun _ _ => cut_nonneg _ _ _ _),hh⟩

variable (C)

omit [NeZero m] in
theorem cost_budget (hJ : ∀ i, (J i).Physical) (hP : S.h = swapM) :
    ∃ D : ℝ, 0 < D ∧ ∀ {h δ : ℝ}, h ∈ Icc (0:ℝ) 1 → 0 < δ →
    ∃ (m : ℕ) (_ : NeZero m) (η : ℝ) (e : Fin m → ℝ) (f : Family e η),
    ∀ᶠ N : ℝ in atTop,
      (∫ σ, aggregate J C e N 0 σ ∂ensemble C d f) ≤ δ ∧
      (∫ σ, aggregate J C e N h σ ∂ensemble C d f) ≤ δ ∧
      ∀ s ∈ Icc (0:ℝ) 1,
        Integrable (aggregate J C e N s) (ensemble C d f) ∧
        (∫ σ, aggregate J C e N s σ ∂ensemble C d f) ≤ D ∧
        ∀ᵐ σ ∂ensemble C d f, 0 ≤ aggregate J C e N s σ ∧ admissible J C e N s σ := by
  choose D hd hu using fun i => uniform_time C i (J i) (hJ i) hP
  refine ⟨1+∑ i, D i,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (hd i)),?_⟩
  intro h δ hh hδ
  let ε := δ / (n+1:ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hs {s} (ht : s ∈ Icc (0:ℝ) 1) : |s| ≤ 1 :=
    by rw [abs_of_nonneg ht.1]; exact ht.2
  have h₁ := eventually_all.mpr (fun i =>
    temporal_samples (s:=0) C (by simp) i (J i) (hJ i) hP hε)
  have h₂ := eventually_all.mpr (fun i =>
    temporal_samples C (hs hh) i (J i) (hJ i) hP hε)
  have he := (eventually_all.mpr hu).and (h₁.and h₂)
  rw [stages,eventually_curry_iff] at he
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 1).and he).exists
  have hm' : NeZero m := ⟨by omega⟩
  rw [eventually_curry_iff] at he
  obtain ⟨η,f,he⟩ := ((cutoffs_ok hm).and he).exists
  refine ⟨m,hm',η,cutoffs m η,f,?_⟩
  have hg : (∑ _ : Fin n, ε) ≤ δ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ε]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [he] with N he
  have ht (s : ℝ) (ht : s ∈ Icc (0:ℝ) 1) :=
    aggregate_estimate J (C:=C) (D:=D) (N:=N) (s:=s) f
      (fun i => he.1 i hm' f s (hs ht))
  refine ⟨?_,?_,fun s hs => ⟨(ht s hs).1,(ht s hs).2.1.trans
    (le_add_of_nonneg_left zero_le_one),(ht s hs).2.2⟩⟩
  · exact (aggregate_estimate J (C:=C) (D:=fun _ => ε) (N:=N) (s:=0) f
      (fun i => he.2.1 i hm' f)).2.1.trans hg
  exact (aggregate_estimate J (C:=C) (D:=fun _ => ε) (N:=N) (s:=h) f
    (fun i => he.2.2 i hm' f)).2.1.trans hg

end Kpz.Profile.Gauge.Shear
