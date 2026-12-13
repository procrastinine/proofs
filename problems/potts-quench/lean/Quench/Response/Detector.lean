module

public import Quench.Response.RealTime

/-!
# Local integrability across the two fronts

For dimensions x between zero and one, the singularities of the commutator are
integrable even at their intersection. In particular the regularized response
converges in L¹ on any bounded window of space and time. We put time first in the
coordinate pair so that a spatial integral is the inner integral in Fubini's theorem.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

def window (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-R) R

def nullCoordinates : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> simp [mul_add, mul_sub]

def envelope (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  |p.1 - p.2| ^ (-x) * |p.1 + p.2| ^ (-x)

variable {x A R : ℝ} {μ : Measure Cone}

theorem abs_power_integrable (hx' : x < 1) (hR : 0 < R) :
    IntegrableOn (fun y : ℝ => |y| ^ (-x)) (Ioo (-R) R) volume := by
  let f := (Ioo (0 : ℝ) R).indicator (fun y => y ^ (-x))
  have hi : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith))
  refine (hi.add hi.comp_neg).integrableOn.congr ?_
  have hn : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with y hy hy'
  rw [Pi.add_apply]
  rcases lt_or_gt_of_ne hy' with hy' | hy'
  · rw [show f y = 0 from indicator_of_notMem (s := Ioo (0 : ℝ) R)
      (a := y) (fun h => not_lt.mpr hy'.le h.1) _,
      zero_add, abs_of_neg hy']
    exact indicator_of_mem (show -y ∈ Ioo 0 R from ⟨by linarith, by linarith [hy.1]⟩) _
  · rw [show f (-y) = 0 from indicator_of_notMem (s := Ioo (0 : ℝ) R)
      (a := -y) (fun h => not_lt.mpr (neg_nonpos.mpr hy'.le) h.1) _, add_zero, abs_of_pos hy']
    exact indicator_of_mem (show y ∈ Ioo 0 R from ⟨hy', hy.2⟩) _

theorem envelope_integrable (hx' : x < 1) (hR : 0 < R) :
    IntegrableOn (envelope x) (window R) volume := by
  let f := (Ioo (-(2*R)) (2*R)).indicator (fun y => |y| ^ (-x))
  let g := fun p : ℝ × ℝ => f p.1 * f p.2
  have hi : Integrable f volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    (abs_power_integrable hx' (by positivity))
  have hj : Integrable g volume := hi.mul_prod hi
  let L := nullCoordinates.toLinearMap
  have hdet : L.det ≠ 0 := by
    rw [show L.det = (nullCoordinates.det : ℝ) from (LinearEquiv.coe_det _).symm]
    exact Units.ne_zero _
  have hk : Integrable g (volume.map L) := by
    rw [Measure.volume_eq_prod, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
    exact hj.smul_measure ENNReal.ofReal_ne_top
  refine (integrableOn_congr_fun (f := g ∘ L) ?_ (measurableSet_Ioo.prod measurableSet_Ioo)).mp
    (hk.comp_measurable L.continuous_of_finiteDimensional.measurable).integrableOn
  intro p hp
  rcases hp with ⟨⟨a,b⟩, ⟨c,d⟩⟩
  change f (p.1 + p.2) * f (p.1 - p.2) = _
  rw [mul_comm]
  have hm : p.1 - p.2 ∈ Ioo (-(2*R)) (2*R) := ⟨by linarith, by linarith⟩
  have hp : p.1 + p.2 ∈ Ioo (-(2*R)) (2*R) := ⟨by linarith, by linarith⟩
  simp only [f, indicator_of_mem hm, indicator_of_mem hp, envelope]

theorem off_front_ae :
    ∀ᵐ p : ℝ × ℝ, p.1 - p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · refine ae_of_all _ fun t => ?_
    have hm : ∀ᵐ y : ℝ, y ≠ t := by simp [ae_iff]
    have hp : ∀ᵐ y : ℝ, y ≠ -t := by simp [ae_iff]
    filter_upwards [hm, hp] with y hy hy'
    exact ⟨sub_ne_zero.mpr (Ne.symm hy), fun h => hy' (by change t + y = 0 at h; linarith)⟩
  · exact (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl.inter
      (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl

theorem norm_branch_le (hx : 0 < x) (σ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ‖branch x σ y‖ ≤ |y| ^ (-x) := by
  rw [branch, norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy)
    (by simpa using abs_im_le_norm ((σ : ℂ) + y * I)) (neg_nonpos.mpr hx.le)

theorem response_power_bound (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    {σ : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} (hm : p.1 - p.2 ≠ 0) (hp : p.1 + p.2 ≠ 0) :
    ‖response (ENNReal.ofReal A • powerSpectrum x) σ p.2 p.1‖ ≤ (2*A) * envelope x p := by
  rw [response, regularized_power hx hx' hA hσ, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul, Complex.norm_of_nonneg hA, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_branch_le hx σ hm)
    (norm_branch_le hx σ hp) (norm_nonneg _) (by positivity)) hA

theorem response_power_measurable (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    {σ : ℝ} (hσ : 0 < σ) :
    Measurable (fun p : ℝ × ℝ => response (ENNReal.ofReal A • powerSpectrum x) σ p.2 p.1) := by
  simp only [response, regularized_power hx hx' hA hσ, branch]
  fun_prop

theorem commutator_measurable (x : ℝ) :
    Measurable (fun p : ℝ × ℝ => commutator x p.2 p.1) := by
  unfold commutator
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  have hm : Measurable (fun p : ℝ × ℝ => if 0 < p.1 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const measurable_const
  fun_prop

theorem commutator_bound (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    {p : ℝ × ℝ} (hm : p.1 - p.2 ≠ 0) (hp : p.1 + p.2 ≠ 0) :
    ‖A * commutator x p.2 p.1‖ ≤ (2*A) * envelope x p := by
  apply le_of_tendsto (response_power hx hx' hA hm hp).norm
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact response_power_bound hx hx' hA hσ hm hp

theorem commutator_integrable (hx : 0 < x) (hx' : x < 1) (hR : 0 < R) :
    IntegrableOn (fun p : ℝ × ℝ => commutator x p.2 p.1) (window R) volume := by
  have hi : Integrable (envelope x) (volume.restrict (window R)) := envelope_integrable hx' hR
  refine (hi.const_mul 2).mono' (commutator_measurable x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae off_front_ae] with p hp
  simpa using commutator_bound hx (by linarith) zero_le_one hp.1 hp.2

theorem response_power_integrable (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    {σ : ℝ} (hσ : 0 < σ) (hR : 0 < R) :
    IntegrableOn (fun p : ℝ × ℝ => response (ENNReal.ofReal A • powerSpectrum x) σ p.2 p.1)
      (window R) volume := by
  have hi : Integrable (envelope x) (volume.restrict (window R)) := envelope_integrable hx' hR
  have h2 : x < 2 := by linarith
  refine (hi.const_mul (2*A)).mono' (response_power_measurable hx h2 hA hσ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae off_front_ae] with p hp
  exact response_power_bound hx h2 hA hσ hp.1 hp.2

/-- Convergence through the fronts in local L¹. The result applies in particular to
abrupt detector windows and uniformly bounded profiles that depend on a parameter. -/
theorem response_L1 (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (hR : 0 < R) :
    Tendsto (fun σ => ∫ p : ℝ × ℝ in window R,
      ‖response (ENNReal.ofReal A • powerSpectrum x) σ p.2 p.1 - A * commutator x p.2 p.1‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Integrable (envelope x) (volume.restrict (window R)) := envelope_integrable hx' hR
  have h2 : x < 2 := by linarith
  conv =>
    rhs
    rw [← integral_zero (α := ℝ × ℝ) (G := ℝ) (μ := volume.restrict (window R))]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => 4*A*envelope x p)
    ?_ ?_ (hi.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((response_power_measurable hx h2 hA hσ).sub
      ((commutator_measurable x).const_mul A)).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [ae_restrict_of_ae off_front_ae] with p hp
    rw [norm_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (response_power_bound hx h2 hA hσ hp.1 hp.2)
      (commutator_bound hx h2 hA hp.1 hp.2)).trans_eq (by ring))
  · filter_upwards [ae_restrict_of_ae off_front_ae] with p hp
    simpa only [sub_self, norm_zero] using
      ((response_power hx h2 hA hp.1 hp.2).sub_const (A * commutator x p.2 p.1)).norm

def detectors : Set (ℝ × ℝ → ℂ) := {f | Measurable f ∧ ∀ p, ‖f p‖ ≤ 1}

def detected (R : ℝ) (g : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ p in window R, f p * (g p : ℂ)

theorem detected_bound {g h : ℝ × ℝ → ℝ} (hg : IntegrableOn g (window R) volume)
    (hh : IntegrableOn h (window R) volume) {f : ℝ × ℝ → ℂ} (hf : f ∈ detectors) :
    dist (detected R h f) (detected R g f) ≤ ∫ p in window R, ‖g p - h p‖ := by
  have hi : Integrable (fun p => (g p : ℂ)) (volume.restrict (window R)) :=
    Integrable.ofReal hg
  have hj : Integrable (fun p => (h p : ℂ)) (volume.restrict (window R)) :=
    Integrable.ofReal hh
  have hf' : AEStronglyMeasurable f (volume.restrict (window R)) := hf.1.aestronglyMeasurable
  have hb := ae_of_all (volume.restrict (window R)) hf.2
  rw [dist_comm, dist_eq_norm, detected, detected,
    ← integral_sub (hi.bdd_mul hf' hb) (hj.bdd_mul hf' hb)]
  refine norm_integral_le_of_norm_le (Integrable.norm (Integrable.sub hg hh)) ?_
  refine ae_of_all _ fun p => ?_
  rw [← mul_sub, ← ofReal_sub, norm_mul, norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf.2 _)

/-- One bound controls all bounded probes simultaneously, including plane waves of
arbitrarily large momentum and indicators of time intervals. -/
theorem detector_universality (hμ : Integrable weight μ) (hf : Spacelike μ)
    {c a d : ℝ} (hx : 0 < x) (hx' : x < 1) (hc : 0 < c) (ha : 0 < a)
    (hd : 0 < d) (hA : 0 ≤ A)
    (hm : ∀ k : ℕ, autocorrelation μ c (a + k * d) = A * (a + k * d) ^ (-2*x))
    (hR : 0 < R) :
    TendstoUniformlyOn (fun σ => detected R (fun p => response μ σ p.2 p.1))
      (detected R (fun p => A * commutator x p.2 p.1)) (𝓝[>] 0) detectors := by
  rw [power_law_spectrum hμ (hf.front hμ) hx (by linarith) hc ha hd hA hm,
    Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    (response_L1 hx hx' hA hR).eventually (gt_mem_nhds hε)] with σ hσ h
  intro f hdet
  exact lt_of_le_of_lt (detected_bound (response_power_integrable hx hx' hA hσ hR)
    (Integrable.const_mul (commutator_integrable hx hx' hR) A) hdet) h

end Quench
end
