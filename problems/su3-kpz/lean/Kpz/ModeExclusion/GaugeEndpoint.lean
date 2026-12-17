import Kpz.ModeExclusion.GaugePairIntegral

/-!
# Endpoint approximation for arbitrary real spatial modulation

First fix the grid size and the modulation, then choose the row
accuracy. Every word satisfying this accuracy has the same limiting
quadratic form, regardless of its time-sampling geometry.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Shear

variable (J : JointRows hS q Q κ) {G : ℝ → ℝ}

def finiteTest (N R s : ℝ) (u : Fin j → ℝ) :=
  ∑ i, ∑ k, (u i/R)*(u k/R) *
    matrixEntry J N (R^2/j) (((k:ℝ)-i)*(R^2/j) + 4*s)

omit [IsMarkovKernel κ] in
lemma finite_limit (hg : CarrierLimit J G) {R : ℝ} (hZ : 0 < R^2 / (j:ℝ))
    (s : ℝ) (u : Fin j → ℝ) :
    Tendsto (fun N => finiteTest J N R s u) atTop (𝓝 (spinTest G R s u)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    (hg.limit hZ _).const_mul _

lemma sum_bound {F H : Fin j → Fin j → ℝ} {D : ℝ} {u : Fin j → ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hr : 1 ≤ R) (h : ∀ i k, |F i k - H i k| ≤ D) :
    |(∑ i, ∑ k, (u i/R)*(u k/R)*F i k) -
      (∑ i, ∑ k, (u i/R)*(u k/R)*H i k)| ≤ (j:ℝ)^2*D := by
  have hq (i) : |u i / R| ≤ 1 := by
    have hp := zero_lt_one.trans_le hr
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact (hu i).trans hr
  have he (i k) : |u i/R * (u k/R)*F i k - (u i/R)*(u k/R)*H i k| ≤ D := by
    rw [← mul_sub,abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (hq i)).trans (hq k))).trans (h i k)
  rw [← Finset.sum_sub_distrib]
  have hb : (∑ _ : Fin j, ∑ _ : Fin j, D) = (j:ℝ)^2 * D := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [←hb]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => he i k))

theorem endpoint [NeZero j] (hg : CarrierLimit J G) (s : ℝ)
    {u : Fin j → ℝ} (hu : ∀ i, |u i| ≤ 1) (hr : 1 ≤ R) (he : 0 < ε) :
    let Z := R^2 / (j:ℝ)
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ N : ℝ in atTop,
      ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel)
        (b : α → Bool) {K : ℝ}, Geometry l K N →
        (∀ i, Integrable (cellCost J a l N Z i) (brillouin ⊗ₘ κ) ∧
          cutVariance N κ (J.listFactor a l N (block α β i)) (offset (Z*N^2)) ≤ δ) →
        Integrable (cutDensity (signalPhase (movingTarget J N s))
          (ratioAt J a l b N)) (brillouin ⊗ₘ κ) →
        cutVariance N κ (signalPhase (movingTarget J N s)) (ratioAt J a l b N) ≤ δ →
        |polarized (test R false u) (test R true u)
          ((cuts β j b).factorTable a l N J) - spinTest G R s u| ≤ ε := by
  intro Z
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne _)
  have hR := zero_lt_one.trans_le hr
  have hZ : 0 < Z := by unfold Z; positivity
  obtain ⟨D,hD,hc⟩ := hg.space hZ
  let τ := ε/(4*j^2*D)
  have ht : 0 < τ := by unfold τ; positivity
  let f (δ : ℝ) := (j:ℝ)^2*(τ*D + price j τ*((j:ℝ)*δ+δ))
  have hf : Continuous f := by unfold f; fun_prop
  have hx : f 0 < ε/2 := by
    simp only [f,τ,mul_zero,add_zero]
    field_simp
    linarith
  have hL := finite_limit J hg hZ s u
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds
    (gt_mem_nhds hx))] with δ hδ
  filter_upwards [hc,hL.eventually (Metric.ball_mem_nhds _ (half_pos he))] with N hN hn
  intro α β _ _ _ _ a l b K g hi hj hk
  have hl : |finiteTest J N R s u - spinTest G R s u| < ε/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hn
  apply (abs_sub_le _ (finiteTest J N R s u) _).trans
  rw [(across_test u false R).expand (across_test u true R)]
  have hb : f δ < ε/2 := hδ
  apply (add_le_add (sum_bound (F:=pairEntry J a l b N)
    (H:=fun i k => matrixEntry J N Z (((k:ℝ)-i)*Z+4*s)) hu hr
    (fun i k => pair_integral J a l b g i k ht hN.1 hN.2
      (fun i => (hi i).1) (fun i => (hi i).2) hj hk)) hl.le).trans
  exact (add_le_add hb.le le_rfl).trans_eq (add_halves _)

end Kpz.Profile.Gauge.Chain
