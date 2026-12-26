import Kpz.ModeExclusion.Intervals

/-!
# Bounding a continuous path by dyadic increments

For a path on the unit interval we sum the tenth powers of its
increments at each dyadic resolution. Weighting the increments
by a factor of 5/4 at each refinement makes the bound on individual
increments decay geometrically. For Brownian motion the resulting
weighted sum still has finite expectation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

namespace Dyadic

def step (f : ℝ → ℝ) (n k : ℕ) :=
  f ((k+1:ℝ) / 2^n) - f ((k:ℝ) / 2^n)

def level (f : ℝ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (2^n), ((5/4:ℝ)^n * step f n k)^10

lemma level_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ level f n :=
  sum_nonneg fun _ _ => by positivity

variable {f : ℝ → ℝ} {A M : ℝ}

private lemma summand (ha : 0 ≤ A) (h : ∀ n, level f n ≤ A^10) (n k : ℕ)
    (hk : k < 2^n) : |step f n k| ≤ (4/5:ℝ)^n * A := by
  have hi : ((5/4:ℝ)^n * step f n k)^10 ≤ A^10 :=
    (single_le_sum (f := fun j => ((5/4:ℝ)^n * step f n j)^10)
      (fun _ _ => by positivity) (mem_range.mpr hk)).trans (h n)
  have he : |(5/4:ℝ)^n * step f n k| ≤ A := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) ha
    rw [Even.pow_abs (by decide : Even 10)]
    exact hi
  rw [abs_mul,abs_of_pos (by positivity : 0 < (5/4:ℝ)^n)] at he
  rw [show (4/5:ℝ)^n = ((5/4:ℝ)^n)⁻¹ by rw [← inv_pow]; norm_num,
    le_inv_mul_iff₀ (by positivity)]
  exact he

private lemma point (ha : 0 ≤ A) (h : ∀ n, level f n ≤ A^10) (n k : ℕ)
    (hk : k ≤ 2^n) :
    |f ((k:ℝ)/2^n) - f 0| ≤ (5 - 4*(4/5:ℝ)^n)*A := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at hk
    interval_cases k
    · norm_num; exact ha
    · simpa [step,show (5:ℝ)-4=1 by norm_num] using summand ha h 0 0 (by decide)
  | succ n ih =>
    have ht : k/2 ≤ 2^n := by rw [pow_succ] at hk; omega
    have hprev := ih (k/2) ht
    have hstep : |f ((k:ℝ)/2^(n+1)) - f ((↑(k/2:ℕ):ℝ)/2^n)| ≤ (4/5:ℝ)^(n+1)*A := by
      have he : ((↑(k/2:ℕ):ℝ)/2^n) = ↑(k/2*2:ℕ)/2^(n+1) := by
        push_cast
        rw [pow_succ]
        field_simp
      rw [he]
      rcases show k/2*2 = k ∨ k/2*2+1 = k by omega with hv|hv
      · rw [hv,sub_self,abs_zero]
        positivity
      have ht' := summand ha h (n+1) (k/2*2) (by omega)
      unfold step at ht'
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, hv] at ht'
      exact ht'
    refine (abs_sub_le _ _ _).trans ((add_le_add hstep hprev).trans ?_)
    rw [pow_succ]
    linarith

theorem bound (hc : Continuous f) (h : ∀ n, level f n ≤ M) (t : ℝ) (ht : 0 ≤ t)
    (hu : t ≤ 1) : (f t - f 0)^10 ≤ 5^10 * M := by
  have hm := (level_nonneg f 0).trans (h 0)
  let A := M ^ ((10:ℕ):ℝ)⁻¹
  have ha : 0 ≤ A := by unfold A; positivity
  have hp : A^10 = M := Real.rpow_inv_natCast_pow hm (by decide)
  have hl := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have he : |f t - f 0| ≤ 5*A := by
    apply le_of_tendsto (((hc.continuousAt.tendsto.comp hl).sub_const (f 0)).abs)
    refine Eventually.of_forall fun n => ?_
    have hk : ⌊t * 2^n⌋₊ ≤ 2^n := by
      have hu' := (Nat.floor_le (by positivity : 0 ≤ t * 2^n)).trans
        (mul_le_of_le_one_left (by positivity) hu)
      exact_mod_cast hu'
    refine (point ha (by rw [hp]; exact h) n _ hk).trans ?_
    gcongr
    exact sub_le_self _ (by positivity)
  rw [← hp, ← mul_pow, ← Even.pow_abs (by decide : Even 10)]
  exact pow_le_pow_left₀ (abs_nonneg _) he _

end Dyadic


omit [IsProbabilityMeasure μ] in
/-- A measurable majorant of a countable family whose expectations
are bounded by a summable series. -/
lemma integrable_majorant {F : ℕ → Ω → ℝ} {a : ℕ → ℝ} (hi : ∀ n, Integrable (F n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] F n) (ha : ∀ n, (∫ ω, F n ω ∂μ) ≤ a n) (hs : Summable a) :
    ∃ M : Ω → ℝ, Measurable M ∧ Integrable M μ ∧ (∫ ω, M ω ∂μ) ≤ ∑' n, a n ∧
      ∀ᵐ ω ∂μ, ∀ n, F n ω ≤ M ω := by
  let U (ω : Ω) := ∑' n, ENNReal.ofReal (F n ω)
  have hm (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (F n ω)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have hu : AEMeasurable U μ := AEMeasurable.tsum hm
  have hp : ∀ n, 0 ≤ a n := fun n => (integral_nonneg_of_ae (hn n)).trans (ha n)
  have hb : (∫⁻ ω, U ω ∂μ) ≤ ENNReal.ofReal (∑' n, a n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
    unfold U
    rw [lintegral_tsum hm]
    apply tsum_le_tsum
    intro n
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (ha n)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hlt := ae_lt_top' hu ht
  have hI := integrable_toReal_of_lintegral_ne_top hu ht
  let e := hI.aemeasurable
  refine ⟨e.mk _, e.measurable_mk,hI.congr e.ae_eq_mk,?_,?_⟩
  · rw [← integral_congr_ae e.ae_eq_mk, integral_toReal hu hlt]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
      (ENNReal.toReal_ofReal (tsum_nonneg hp)).le
  · filter_upwards [hlt,e.ae_eq_mk,ae_all_iff.mpr hn] with ω hω he hnω n
    rw [← he]
    exact (ENNReal.toReal_ofReal (show 0 ≤ F n ω from hnω n)).symm.le.trans
      (ENNReal.toReal_mono hω.ne (le_tsum (fun j => ENNReal.ofReal (F j ω)) n))


end Kpz.ModeExclusion
