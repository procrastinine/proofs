import Kpz.Transport.MomentsKernel
import Kpz.Main
import Kpz.Transport.BondRegular
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Setting

/-- A small-ball estimate implies a uniform bound for every fractional inverse power of
smaller order. The real power convention at the origin makes the statement valid with atoms. -/
theorem negative_moment_of_small_ball {r α C m : ℝ} (hr : r < 0) (hα : -r < α)
    (hC : 0 ≤ C) (hm0 : 0 ≤ m) :
    ∃ M : ℝ, ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ univ ≤ ENNReal.ofReal m →
      (∀ v : ℝ, 0 < v → (μ (Icc (-v) v)).toReal ≤ C*v^α) →
      Integrable (fun ω : ℝ => |ω|^r) μ ∧ (∫ ω : ℝ, |ω|^r ∂μ) ≤ M := by
  let z := r⁻¹*α
  have hz : z < -1 := by dsimp [z]; rw [inv_mul_eq_div, div_lt_iff_of_neg hr]; linarith
  let g := fun t : ℝ => C*t^z
  have hg : IntegrableOn g (Ioi 1) := (integrableOn_Ioi_rpow_of_lt hz (by norm_num)).const_mul C
  let M := m + ∫ t in Ioi 1, g t
  refine ⟨M,?_⟩
  intro μ _ hmass hball
  let f := fun ω : ℝ => |ω|^r
  have hf0 (ω : ℝ) : 0 ≤ f ω := Real.rpow_nonneg (abs_nonneg _) _
  have hm : Measurable f := by dsimp [f]; fun_prop
  have H (t : ℝ) (ht : 0 < t) : μ {ω | t < f ω} ≤ ENNReal.ofReal (g t) := by
    let u := t^r⁻¹
    have hu : 0 < u := Real.rpow_pos_of_pos ht _
    have hsub : {ω | t < f ω} ⊆ Icc (-u) u := by
      intro ω hw
      have hω : 0 < |ω| := by
        by_contra! h
        have hh := le_antisymm h (abs_nonneg ω)
        change t < |ω|^r at hw
        rw [hh,Real.zero_rpow hr.ne] at hw
        linarith
      have hh := (Real.lt_rpow_inv_iff_of_neg hω ht hr).mpr hw
      exact ⟨by linarith [neg_abs_le ω], by linarith [le_abs_self ω]⟩
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Icc (-u) u))]
    apply ENNReal.ofReal_le_ofReal
    exact (hball u hu).trans_eq (by dsimp only [g,u,z]; rw [← Real.rpow_mul ht.le])
  have H2 (t : ℝ) : μ {ω | t < f ω} ≤ ENNReal.ofReal m := (measure_mono (subset_univ _)).trans hmass
  have hkey := lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf0) hm.aemeasurable
  have hbound : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal M := by
    rw [hkey, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have ho : (∫⁻ t in Ioc (0:ℝ) 1, μ {ω | t < f ω}) ≤ ENNReal.ofReal m := by
      calc _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, ENNReal.ofReal m := lintegral_mono H2
        _ = _ := by simp
    have hg0 : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), 0 ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _)
    have ho' : (∫⁻ t in Ioi (1:ℝ), μ {ω | t < f ω}) ≤ ENNReal.ofReal (∫ t in Ioi 1, g t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg hg0]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact H t (zero_lt_one.trans (mem_Ioi.mp ht))
    have hh := add_le_add ho ho'
    refine hh.trans_eq ?_
    dsimp only [M]
    rw [ENNReal.ofReal_add hm0 (integral_nonneg_of_ae hg0)]
  have hint : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint,?_⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0), ENNReal.toReal_ofReal (integral_nonneg hf0),
    ENNReal.toReal_ofReal (by dsimp [M]; apply add_nonneg hm0; apply setIntegral_nonneg measurableSet_Ioi; intro t ht; exact mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp ht).le) _))] at this
  exact this

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

/-- **Negative moments of `I_k`** (from thm:current): for `-2/3 < r < 0`, `∫ |ω|^r dI_k` is bounded
uniformly in `k`, for every chain with the constants `c`. -/
theorem current_negative_moment_bound (c : LConsts) {r : ℝ} (hr : r < 0) (hr' : -(2/3) < r) :
    ∃ M : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ),
      Integrable (fun ω : ℝ => |ω|^r) (X.I k) ∧ (∫ ω : ℝ, |ω|^r ∂X.I k) ≤ M := by
  let α := (2/3-r)/2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα : α < 2/3 := by dsimp [α]; linarith
  obtain ⟨C,hC⟩ := current c α hα0 hα
  obtain ⟨M,hM⟩ := negative_moment_of_small_ball (r := r) (α := α) hr (by dsimp [α]; linarith)
    (le_max_left 0 C) c.ι_pos.le
  refine ⟨M,fun H _ _ _ X k => ?_⟩
  haveI := X.isFiniteMeasure_I k
  exact hM (X.I k) (X.I_univ k).le (fun v hv => (hC H X k v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg hv.le _)))

end Kpz.LaxChain

namespace Kpz.Transport

open Kpz.Setting Kpz.LaxChain

variable {d : ℕ} [NeZero d]

theorem current_negative_moment_bound (hd : 2 ≤ d) {r : ℝ} (hr : r < 0) (hr' : -(2/3) < r) :
    ∃ M : ℝ, ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      Integrable (fun ω : ℝ => |ω|^r) (Ik q k) ∧ (∫ ω : ℝ, |ω|^r ∂Ik q k) ≤ M := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨M, hM⟩ := LaxChain.current_negative_moment_bound (toL c) hr hr'
  refine ⟨M, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, -, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ hM _ X k
end Kpz.Transport
