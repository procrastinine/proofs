module

public import Kpz.Profile.WavePainleveTruncate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructing the normalized weight at the right endpoint
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

variable {q v H F G U V I : ℝ → ℝ} {y a b : ℝ}

/-- A positive integrand with an exponential bound has a primitive
normalized to vanish at the right endpoint. -/
lemma tail_primitive {g : ℝ → ℝ} {c K : ℝ} (hc : 1 ≤ c)
    (hg : Continuous g) (hp : ∀ s, 0 ≤ g s)
    (hb : ∀ᶠ s in atTop, g s ≤ K * tailExp c s) :
    ∃ f, (∀ s, HasDerivAt f (-(g s)) s) ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ s, 0 ≤ f s) ∧ ∀ᶠ s in atTop, f s ≤ K * tailExp c s := by
  let P (s : ℝ) := ∫ x in (0:ℝ)..s, g x
  have hd (s : ℝ) : HasDerivAt P (g s) s := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hm : Monotone P := fun _ _ h => growing h (fun z _ => ⟨_,hd z,hp z⟩)
  have hc' : 0 < c := by linarith
  obtain ⟨s,hs⟩ := eventually_atTop.1 hb
  have hb' (x : ℝ) (hx : s ≤ x) : g x ≤ c*K*tailExp c x := by
    rw [mul_assoc]
    exact (hs x hx).trans (le_mul_of_one_le_left ((hp x).trans (hs x hx)) hc)
  have hP : BddAbove (range P) := by
    refine ⟨P s + K*tailExp c s,?_⟩
    rintro _ ⟨x,rfl⟩
    rcases le_total x s with hx|hx
    · exact (hm hx).trans (le_add_of_nonneg_right ((hp s).trans (hs s le_rfl)))
    apply (le_add_of_nonneg_right ((hp x).trans (hs x hx)) (a:=P x)).trans
    apply falling (f:=fun u => P u + K*tailExp c u) hx
    exact fun z hz => ⟨_,(hd z).add ((tail_deriv c z).const_mul K),
      by linarith only [hb' z hz.1]⟩
  have ht := tendsto_atTop_ciSup hm hP
  let L := ⨆ x, P x
  refine ⟨fun x => L - P x,fun x => (hd x).const_sub L,?_,
    fun x => sub_nonneg.mpr (le_ciSup hP x),?_⟩
  · simpa only [L,sub_self] using (ht.const_sub L)
  filter_upwards [eventually_ge_atTop s] with x hx
  have h₀ := tail_control (d:=K) (x:=x) ht hc'
    (fun z hz => ⟨_,hd z,hb' z (hx.trans hz)⟩)
  exact sub_le_iff_le_add'.mpr h₀

theorem HastingsMcLeod.weight (h : HastingsMcLeod q v) (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ H F, Weight q b H F ∧
      ∀ᶠ s in atTop, 1-F s ≤ (b*q 36^2) * tailExp 6 s := by
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun s => (h.first s).continuousAt
  have hg : ∀ᶠ s in atTop, b*q s^2 ≤ b*q 36^2 * tailExp 6 s := by
    filter_upwards [eventually_ge_atTop (36:ℝ)] with s hs
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb.1
    apply (pow_le_pow_left₀ (h.positive s).le (h.exponential hs) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (sq_le (tail_pos 6 s).le (tail_le_one (by norm_num) hs)) (sq_nonneg _)
  obtain ⟨H,hH,hL,hP,hT⟩ := tail_primitive (by norm_num : (1:ℝ) ≤ 6)
    (continuous_const.mul (hc.pow 2)) (fun s => mul_nonneg hb.1 (sq_nonneg _)) hg
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  obtain ⟨J,hJ,hJ₀,_,hJ₁⟩ := tail_primitive (by norm_num : (1:ℝ) ≤ 6) hcont hP hT
  refine ⟨H,fun s => exp (-J s),⟨hb,?_,?_,hL,?_,fun _ => (exp_pos _).le⟩,?_⟩
  · intro s
    rw [neg_mul]
    exact hH s
  · intro s
    exact (hJ s).neg.exp.congr_deriv (by simp [mul_comm])
  · simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hJ₀.neg)
  filter_upwards [hJ₁] with s hs using by linarith only [add_one_le_exp (-J s),hs]


end Kpz.Profile.Painleve
