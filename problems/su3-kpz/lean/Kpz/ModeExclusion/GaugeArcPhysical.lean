import Kpz.ModeExclusion.GaugeArcTests
import Kpz.ModeExclusion.GaugeTestLabels
import Kpz.ModeExclusion.GaugeEndpoint

/-!
# From one admissible sample to the three cut tests

The ratio of the two flanks agrees exactly with the Poisson product.
The weighted spatial tests converge at the endpoints. At intermediate
mesh points the operator norm of each unit phase controls the rotation
test by the cost of realizing the translated time phase.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Kpz.Profile.Gauge.Chain Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {C : Cutoff} {p : Place}
  {e : Fin m → ℝ} 

variable (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))

variable {j : ℕ} [NeZero j] {G : ℝ → ℝ} {D h R δ K ρ : ℝ} {u : Fin j → ℝ}

def boundedTime (D : ℝ) :=
  ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
    Integrable (cutDensity (signalPhase (movingTarget (J i) N s)) 1) (brillouin ⊗ₘ κ i) ∧
    cutVariance N (κ i) (signalPhase (movingTarget (J i) N s)) 1 ≤ D

omit [∀ i, IsMarkovKernel (κ i)] in
lemma time_bound (hg : ∀ i, CarrierLimit (J i) G) : ∃ D, 0 < D ∧ boundedTime J D := by
  choose L hl hm using fun i => (hg i).time
  refine ⟨1 + ∑ i, L i,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (hl i).le),?_⟩
  filter_upwards [eventually_all.mpr hm] with N hN s hs i
  exact ⟨(hN i s hs).1,(hN i s hs).2.trans ((Finset.single_le_sum (f:=L)
    (fun k _ => (hl k).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))⟩

def Cells {β : Type} [Fintype β] (l : Fin j × β → RowLabel) (a : Fin j × β → Fin (d-1))
    (Z δ : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ s ∈ Icc (0:ℝ) 1, ∀ i (r : Fin j),
    let F := (J i).listFactor a (fun k => moved (l k) s) N
      ((Finset.univ : Finset β).toList.map (fun x => (r,x)))
    Integrable (cutDensity F (offset (Z*N^2))) (brillouin ⊗ₘ κ i) ∧
      cutVariance N (κ i) F (offset (Z*N^2)) ≤ δ

set_option maxHeartbeats 800000 in
theorem on_arc (hg : ∀ i, CarrierLimit (J i) G)
    {W : ℝ} (hp : boundedTime J W) (hu : ∀ i, |u i| ≤ 1)
    (hr : 1 ≤ R) (hh : h ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (hv : ∀ i, |u i| ≤ K) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {β : Type} [Fintype β] [DecidableEq β]
      (l : Fin j × β → RowLabel) (a : Fin j × β → Fin (d-1)),
      Cells J l a (R^2/j) δ → ∀ {m η} {e : Fin m → ℝ} (f : Family e η)
      (σ : Sample (Point d m)), ArcSample J C l f σ h δ D →
      ∀ {ρ : ℝ} (hs : Small (labels l f σ) Sum.inl R K ρ),
      (tests d (flankSign C e σ) hs hv hv).OnArc J (colours a σ) h (spinTest G R 0 u)
        (spinTest G R h u) (2*(W+D)) ε := by
  have h₀ := eventually_all.mpr fun i => Gauge.Chain.endpoint (J i) (hg i) 0 hu hr he
  have h₁ := eventually_all.mpr fun i => Gauge.Chain.endpoint (J i) (hg i) h hu hr he
  filter_upwards [h₀,h₁] with δ h₀ h₁
  intro β _ _ l a hc m η e f σ hσ ρ hs
  let b := flankSign C e σ
  let Y (s : ℝ) := fun i => moved (labels l f σ i) s
  let A := colours a σ
  apply hσ.mesh.mono
  intro p hp'
  obtain ⟨U,hU⟩ := hp'.exists
  refine ⟨U,(hU.and_eventually (hc.and (hp.and ((eventually_all.mpr h₀).and
    (eventually_all.mpr h₁))))).mono ?_⟩
  rintro N ⟨⟨hm,hx,hy,hw⟩,hc,hp,h₀,h₁⟩
  have hgrid (s) (h : s ∈ Icc (0:ℝ) 1) (i) (r : Fin j) :
      Integrable (cellCost (J i) A (Y s) N (R^2/j) r) (brillouin ⊗ₘ κ i) ∧
      cutVariance N (κ i) ((J i).listFactor A (Y s) N (block (Fin σ.1) β r))
        (offset (R^2/j*N^2)) ≤ δ := by
    unfold cellCost
    rw [block_factor (J i) a l f σ N s r]
    exact hc s h i r
  have ha (s) (h : admissible J C e N s σ) (i) :
      Integrable (cutDensity (signalPhase (movingTarget (J i) N s))
        (ratioAt (J i) A (Y s) b N)) (brillouin ⊗ₘ κ i) ∧
      cutVariance N (κ i) (signalPhase (movingTarget (J i) N s))
        (ratioAt (J i) A (Y s) b N) ≤ aggregate J C e N s σ := by
    rw [ratio_sample (J i) a l C f σ hσ.good N s]
    exact ⟨h i,aggregate_le J C e N s σ i⟩
  refine ⟨hm.mono (fun _ hv => hv.1),fun i => h₀ i A (Y 0) b hm.1.1
    (hgrid _ (left_mem_Icc.mpr zero_le_one) i) (ha _ hm.1.2 i).1
    ((ha _ hm.1.2 i).2.trans hx),fun i => h₁ i A (Y h) b hm.2.1.1
      (hgrid _ hh i) (ha _ hm.2.1.2 i).1 ((ha _ hm.2.1.2 i).2.trans hy),?_⟩
  let v (k : Fin (p+1)) := aggregate J C e N (node h p k) σ
  refine ⟨fun k => R^2 * (2*(W+v k)),?_,?_⟩
  · rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg R)).trans_eq
    ring
  intro k i
  have hkt := hp _ (node_mem hh k) i
  have hk := ha _ (hm.2.2 k).2 i
  apply (Gauge.Chain.turn_bound (J i) A (Y _) b (hm.2.2 k).1 R hkt.1 hk.1).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hkt.2 hk.2)
    (by norm_num)) (sq_nonneg _)

end Kpz.Profile.Gauge.Shear
