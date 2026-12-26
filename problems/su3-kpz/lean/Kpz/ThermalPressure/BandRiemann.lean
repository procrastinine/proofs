import Mathlib

/-!
# Riemann sums of random integrals

An integral `∫ f(u) G(u) du` with an integrable weight `f` and a bounded
random function `G` is approximated by the Riemann sum over the cells of
side `Δ` covering `[-K Δ, K Δ]`, evaluating `G` at the left end of each
cell. In mean the error is controlled by the tail of `f` and by the
modulus of continuity of `G` in mean.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Kpz.ThermalPressure.Riemann

/-- The left ends of the cells. -/
def node (Δ : ℝ) (K k : ℕ) : ℝ := ((k:ℝ) - K) * Δ

lemma node_zero (Δ : ℝ) (K : ℕ) : node Δ K 0 = -(K * Δ) := by simp [node]

lemma node_end (Δ : ℝ) (K : ℕ) : node Δ K (2*K) = K * Δ := by
  simp only [node]; push_cast; ring

lemma node_succ (Δ : ℝ) (K k : ℕ) : node Δ K (k+1) = node Δ K k + Δ := by
  simp only [node]; push_cast; ring

lemma node_le (hΔ : 0 ≤ Δ) (K k : ℕ) : node Δ K k ≤ node Δ K (k+1) := by
  rw [node_succ]; linarith

/-- Pointwise error of the Riemann sum. -/
lemma cell_split (f g : ℝ → ℝ) (hf : Integrable f) (hg : Measurable g) (hg₁ : ∀ u, |g u| ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (K : ℕ) :
    |(∫ u, f u * g u) - ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), f u) * g (node Δ K k)| ≤
      (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |f u|) + ∑ k ∈ Finset.range (2*K),
        ∫ u in node Δ K k..node Δ K (k+1), |f u| * |g u - g (node Δ K k)| := by
  have hfg : Integrable (fun u => f u * g u) :=
    hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (.of_forall fun u => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg₁ u))
  have hI (k : ℕ) : IntervalIntegrable (fun u => f u * g u) volume (node Δ K k) (node Δ K (k+1)) :=
    hfg.intervalIntegrable
  have hsplit := integral_add_compl (s := Ioc (-(K*Δ)) (K*Δ)) measurableSet_Ioc hfg
  have hK₀ : 0 ≤ (K:ℝ)*Δ := by positivity
  have hK : -(K*Δ) ≤ K*Δ := by linarith
  have hint : (∫ u in Ioc (-(K*Δ)) (K*Δ), f u * g u) =
      ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), f u * g u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hI k),node_zero,node_end,
      intervalIntegral.integral_of_le hK]
  rw [hint] at hsplit
  rw [← hsplit]
  have hc (k : ℕ) : (∫ u in node Δ K k..node Δ K (k+1), f u) * g (node Δ K k) =
      ∫ u in node Δ K k..node Δ K (k+1), f u * g (node Δ K k) :=
    (intervalIntegral.integral_mul_const _ _).symm
  simp only [hc]
  have hd : ∑ k ∈ Finset.range (2*K), (∫ u in node Δ K k..node Δ K (k+1), f u * g u) -
      ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), f u * g (node Δ K k) =
      ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), f u * (g u - g (node Δ K k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intervalIntegral.integral_sub (hI k) (hf.intervalIntegrable.mul_const _)]
    congr 1; ext u; ring
  calc |(∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), f u * g u) +
        (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, f u * g u) -
        ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), f u * g (node Δ K k)|
      = |(∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, f u * g u) + ∑ k ∈ Finset.range (2*K),
          ∫ u in node Δ K k..node Δ K (k+1), f u * (g u - g (node Δ K k))| := by
        rw [← hd]; ring_nf
    _ ≤ |∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, f u * g u| + ∑ k ∈ Finset.range (2*K),
          |∫ u in node Δ K k..node Δ K (k+1), f u * (g u - g (node Δ K k))| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
        · rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hfg.integrableOn.norm
            hf.integrableOn.abs measurableSet_Ioc.compl fun u _ => ?_)
          rw [Real.norm_eq_abs,abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hg₁ u)
        · refine (intervalIntegral.abs_integral_le_integral_abs (node_le hΔ K k)).trans
            (le_of_eq ?_)
          congr 1; ext u; rw [abs_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The mean error of the Riemann sum. -/
theorem cell_moment (f : ℝ → ℝ) (hf : Integrable f) (hfm : Measurable f) (G : Ω → ℝ → ℝ)
    (hG : Measurable (Function.uncurry G)) (hG₁ : ∀ w u, |G w u| ≤ 1) {Δ L : ℝ} (hΔ : 0 ≤ Δ)
    (hL : 0 ≤ L)
    (hmod : ∀ v u, v ≤ u → u ≤ v + Δ → ∫⁻ w, ‖G w u - G w v‖ₑ ∂μ ≤ ENNReal.ofReal (L*Δ))
    (K : ℕ) :
    ∫⁻ w, ‖(∫ u, f u * G w u) - ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), f u) * G w (node Δ K k)‖ₑ ∂μ ≤
      ENNReal.ofReal (μ.real univ * (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |f u|) +
        L * Δ * ∫ u, |f u|) := by
  set T := ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |f u|
  have hT : 0 ≤ T := setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
  have hGw (w : Ω) : Measurable (G w) := hG.comp (measurable_const.prodMk measurable_id)
  have hcell (k : ℕ) (w : Ω) :
      ENNReal.ofReal (∫ u in node Δ K k..node Δ K (k+1), |f u| * |G w u - G w (node Δ K k)|) =
        ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)), ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ := by
    rw [intervalIntegral.integral_of_le (node_le hΔ K k),ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _),Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
    · refine (hf.integrableOn.abs.mul_const 2).mono' ((hfm.abs.mul ((hGw w).sub
        measurable_const).abs).aestronglyMeasurable) (.of_forall fun u => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [hG₁ w u,hG₁ w (node Δ K k)])
    · exact .of_forall fun u => by positivity
  have hpt (w : Ω) : ‖(∫ u, f u * G w u) - ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), f u) * G w (node Δ K k)‖ₑ ≤
      ENNReal.ofReal T + ∑ k ∈ Finset.range (2*K),
        ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)), ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (cell_split f (G w) hf (hGw w) (hG₁ w) hΔ K)).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_add hT (Finset.sum_nonneg fun k _ =>
      intervalIntegral.integral_nonneg (node_le hΔ K k) fun u _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg fun k _ =>
        intervalIntegral.integral_nonneg (node_le hΔ K k) fun u _ => by positivity]
    simp only [hcell]
  have hm (k : ℕ) : Measurable (Function.uncurry fun w u =>
      ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ) :=
    (hfm.comp measurable_snd).enorm.mul (hG.sub (hG.comp (measurable_fst.prodMk
      measurable_const))).enorm
  have hswap (k : ℕ) : ∫⁻ w, (∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)),
      ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ) ∂μ ≤
      ENNReal.ofReal (L*Δ) * ENNReal.ofReal (∫ u in node Δ K k..node Δ K (k+1), |f u|) := by
    rw [lintegral_lintegral_swap (hm k).aemeasurable]
    calc ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)), (∫⁻ w, ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ ∂μ)
        = ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)),
            ‖f u‖ₑ * ∫⁻ w, ‖G w u - G w (node Δ K k)‖ₑ ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          exact lintegral_const_mul _ ((hG.comp (measurable_id.prodMk measurable_const)).sub
            (hG.comp (measurable_id.prodMk measurable_const))).enorm
      _ ≤ ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)), ‖f u‖ₑ * ENNReal.ofReal (L*Δ) := by
          refine setLIntegral_mono (hfm.enorm.mul_const _) fun u hu => ?_
          exact mul_le_mul_right (hmod _ _ hu.1.le (by rw [← node_succ]; exact hu.2)) _
      _ = ENNReal.ofReal (L*Δ) * ENNReal.ofReal (∫ u in node Δ K k..node Δ K (k+1), |f u|) := by
          rw [lintegral_mul_const _ hfm.enorm,mul_comm,intervalIntegral.integral_of_le
            (node_le hΔ K k),ofReal_integral_eq_lintegral_ofReal hf.integrableOn.abs
            (.of_forall fun u => abs_nonneg _)]
          simp only [Real.enorm_eq_ofReal_abs]
  have hsum : ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), |f u| ≤ ∫ u, |f u| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.abs.intervalIntegrable),
      node_zero,node_end,intervalIntegral.integral_of_le (by
        have : 0 ≤ (K:ℝ)*Δ := by positivity
        linarith)]
    exact setIntegral_le_integral hf.abs (.of_forall fun u => abs_nonneg _)
  have hmw (k : ℕ) : Measurable fun w => ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)),
      ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ := (hm k).lintegral_prod_right'
  calc ∫⁻ w, ‖(∫ u, f u * G w u) - ∑ k ∈ Finset.range (2*K),
        (∫ u in node Δ K k..node Δ K (k+1), f u) * G w (node Δ K k)‖ₑ ∂μ
      ≤ ∫⁻ w, (ENNReal.ofReal T + ∑ k ∈ Finset.range (2*K),
          ∫⁻ u in Ioc (node Δ K k) (node Δ K (k+1)), ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal T * μ univ + ∑ k ∈ Finset.range (2*K), ∫⁻ w, (∫⁻ u in
          Ioc (node Δ K k) (node Δ K (k+1)), ‖f u‖ₑ * ‖G w u - G w (node Δ K k)‖ₑ) ∂μ := by
        rw [lintegral_add_left measurable_const,lintegral_const,
          lintegral_finsetSum _ fun k _ => hmw k]
    _ ≤ ENNReal.ofReal T * μ univ + ∑ k ∈ Finset.range (2*K),
          ENNReal.ofReal (L*Δ) * ENNReal.ofReal (∫ u in node Δ K k..node Δ K (k+1), |f u|) := by
        gcongr with k
        exact hswap k
    _ = ENNReal.ofReal (μ.real univ * T + L * Δ *
          ∑ k ∈ Finset.range (2*K), ∫ u in node Δ K k..node Δ K (k+1), |f u|) := by
        have hn (k : ℕ) : 0 ≤ ∫ u in node Δ K k..node Δ K (k+1), |f u| :=
          intervalIntegral.integral_nonneg (node_le hΔ K k) fun u _ => abs_nonneg _
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k _ => hn k))]
        congr 1
        · rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top μ univ),
            mul_comm]
        · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ L*Δ),
            ENNReal.ofReal_sum_of_nonneg fun k _ => hn k,Finset.mul_sum]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

end Kpz.ThermalPressure.Riemann
