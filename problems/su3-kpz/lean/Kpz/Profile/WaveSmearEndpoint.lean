import Kpz.Profile.WavePairContinuous

/-!
# Passing an integrated bound to the fused row

The norm of a pointwise limit of word coefficients is at most the
lower limit of the norms. Since the integration uses a bounded interval,
dominated convergence for each coefficient is enough to apply this fact.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

variable {d : ℕ} [NeZero d] {f : ℝ → Hs d} {F : ℕ → ℝ → Hs d}

theorem endpoint_bound {K : ℝ} (hi : ∀ n, IntegrableOn (F n) (Icc a b))
    (hf : IntegrableOn f (Icc a b))
    (hc : ∀ u w, Tendsto (fun n => F n u w) atTop (𝓝 (f u w)))
    (hb : ∀ n, ∀ u ∈ Icc a b, ‖F n u‖ ≤ K)
    (h : ∀ n, ‖∫ u in Icc a b, F n u‖ ≤ B) :
    ‖∫ u in Icc a b, f u‖ ≤ B := by
  refine lp.norm_le_of_tendsto (l := (atTop : Filter ℕ)) (.of_forall h) (tendsto_pi_nhds.mpr ?_)
  intro w
  have he (g : ℝ → Hs d) (hg : IntegrableOn g (Icc a b)) :
      (∫ u in Icc a b, g u) w = ∫ u in Icc a b, ⟪ew w,g u⟫_ℂ := by
    rw [integral_inner hg,inner_ew_left]
  change Tendsto (fun n => (∫ u in Icc a b, F n u) w) atTop
    (𝓝 ((∫ u in Icc a b, f u) w))
  simp_rw [fun n => he _ (hi n),he _ hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (hi n).aestronglyMeasurable.const_inner) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [inner_ew_left]
    exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (hb n u hu)
  · filter_upwards with u
    simp only [inner_ew_left]
    exact hc u w

variable {t : ℝ}

lemma unit_parameter (ht : t ∈ Icc (0:ℝ) 1) : |t| ≤ 1 := by
  rw [abs_of_nonneg ht.1]
  exact ht.2

lemma interior_parameter (ht : t ∈ Ico (0:ℝ) 1) : |t| < 1 := by
  rw [abs_of_nonneg ht.1]
  exact ht.2

lemma unit_coe (ht : t ∈ Ico (0:ℝ) 1) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩

def grid (t : ℝ) (n : ℕ) := 1-(1-t)/((n:ℝ)+1)

lemma grid_bounds (ht : t ∈ Ico (0:ℝ) 1) (n : ℕ) :
    t ≤ grid t n ∧ grid t n ∈ Ico (0:ℝ) 1 := by
  have h : 0 < 1-t := by linarith [ht.2]
  have hg : (1-t)/((n:ℝ)+1) ≤ 1-t :=
    div_le_self h.le (by simp)
  unfold grid
  have hp : 0 < (1-t)/((n:ℝ)+1) := by positivity
  exact ⟨by linarith,by constructor <;> linarith [ht.1]⟩

lemma grid_limit (t : ℝ) : Tendsto (grid t) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold grid
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds.div_atTop (a := 1-t) h)

end Kpz.Profile.Cut.Smear
