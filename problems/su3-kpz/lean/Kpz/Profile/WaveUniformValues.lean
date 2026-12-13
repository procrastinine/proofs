module

public import Kpz.Profile.WaveUniformComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Point values from interval averages

When the oscillation around each point vanishes uniformly at large
indices, convergence of the integrals of a sequence of functions on
intervals determines its pointwise limit.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

open MeasureTheory

variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {p : ℝ}

def FlatAt (G : ℕ → ℝ → ℝ) (p : ℝ) : Prop :=
  Tendsto (fun i : ℕ × ℝ => |G i.1 i.2 - G i.1 p|) (atTop ×ˢ 𝓝 p) (𝓝 0)

private lemma interval_bound {r ε : ℝ} (hr : 0 < r) (hg : Integrable g)
    (hs : ∀ x ∈ Icc p (p+r), |g x - g p| < ε) :
    |(∫ x in Icc p (p+r), g x)/r - g p| ≤ ε := by
  have hu := setIntegral_mono_on hg.integrableOn (integrableOn_const (C:=g p+ε) (by simp))
    (measurableSet_Icc (a:=p) (b:=p+r)) (fun x hx => by linarith [(abs_lt.mp (hs x hx)).2])
  have hl := setIntegral_mono_on (integrableOn_const (C:=g p-ε) (by simp)) hg.integrableOn
    (measurableSet_Icc (a:=p) (b:=p+r)) (fun x hx => by linarith [(abs_lt.mp (hs x hx)).1])
  rw [setIntegral_const,volume_real_Icc,add_sub_cancel_left,max_eq_left hr.le,smul_eq_mul] at hu hl
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀' hr,div_le_iff₀' hr]
  constructor <;> linarith

lemma FlatAt.pointwise (hf : FlatAt G p) (hg : Integrable g) (hc : ContinuousAt g p)
    (hi : ∀ᶠ d in atTop, Integrable (G d))
    (ht : ∀ r : ℝ, 0 < r → Tendsto (fun d => ∫ x in Icc p (p+r), G d x)
      atTop (𝓝 (∫ x in Icc p (p+r), g x))) :
    Tendsto (fun d => G d p) atTop (𝓝 (g p)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have h := Tendsto.eventually_lt_const he' hf
  obtain ⟨D,hD,S,hS,hDS⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp
    (hS.and (Metric.tendsto_nhds.mp hc.tendsto _ he'))
  have hp := half_pos hr
  have hm : ∀ x ∈ Icc p (p+r/2), S x ∧ |g x-g p| < ε/3 := by
    intro x hx
    have h₁ : dist x p < r := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    simpa only [Real.dist_eq] using hR h₁
  have hu := Metric.tendsto_nhds.mp ((ht _ hp).div_const (r/2)) _ he'
  filter_upwards [hD,hi,hu] with d hd hi' hu'
  have hb := interval_bound (p:=p) (ε:=ε/3) hp hi' (fun x hx => hDS hd (hm x hx).1)
  have ha := interval_bound (p:=p) (ε:=ε/3) hp hg (fun x hx => (hm x hx).2)
  rw [Real.dist_eq] at hu' ⊢
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,hu',abs_sub_le (G d p) ((∫ x in Icc p (p+r/2), G d x)/(r/2)) (g p),
    abs_sub_le ((∫ x in Icc p (p+r/2), G d x)/(r/2)) ((∫ x in Icc p (p+r/2), g x)/(r/2)) (g p)]

lemma local_of_flat (hf : ∀ x, FlatAt G x) (hc : Continuous g)
    (ht : ∀ x, Tendsto (fun d => G d x) atTop (𝓝 (g x))) :
    TendstoLocallyUniformly G g atTop := by
  rw [tendstoLocallyUniformly_iff_filter]
  intro x
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have hu := (Metric.tendsto_nhds.mp (ht x) _ he').prod_mk
    (Metric.tendsto_nhds.mp (hc.tendsto x) _ he')
  filter_upwards [hu,Tendsto.eventually_lt_const he' (hf x)] with i hi hf'
  obtain ⟨h₁,h₂⟩ := hi
  rw [Real.dist_eq] at h₁ h₂ ⊢
  rw [abs_sub_comm] at h₁ hf'
  linarith only [h₁,h₂,hf',abs_sub_le (g i.2) (g x) (G i.1 i.2),
    abs_sub_le (g x) (G i.1 x) (G i.1 i.2)]

end Kpz.Profile.UniformColour
