module

public import Kpz.Headline.Scaling
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Testing a possible scaling limit of the open-chain correlations

The matrix definition fixes the thermodynamic correlation uniquely.
The uniform error in the scaling theorem gives an integrable majorant
for its cosine transform against an exponentially decaying packet.
-/

@[expose] public section

noncomputable section

open Real Set Filter Matrix
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c c' : ℝ → ℤ → ℝ}

/-- The thermodynamic limit of the open-chain traces for a given probe. -/
def Thermodynamic (q : Matrix (Fin d) (Fin d) ℂ) (c : ℝ → ℤ → ℝ) : Prop :=
  ∀ t x, Tendsto (fun L : ℕ => correlation q L t x) atTop (𝓝 (c t x : ℂ))

lemma Thermodynamic.unique (h : Thermodynamic q c) (h' : Thermodynamic q c') : c = c' := by
  funext t x
  exact Complex.ofReal_injective (tendsto_nhds_unique (h t x) (h' t x))

/-- Space is rescaled by N² and time by N³. -/
def rescaled (c : ℝ → ℤ → ℝ) (N k : ℝ) := ∑' x : ℤ, cos (k/N^2*x) * c (N^3) x

lemma measurable_rescaled (c : ℝ → ℤ → ℝ) (N : ℝ) : Measurable (rescaled c N) := by
  unfold rescaled
  exact Measurable.tsum (fun (x : ℤ) =>
    (show Continuous fun k : ℝ => cos (k/N^2*x) * c (N^3) x by fun_prop).measurable)

/-- Only the power error and the bound on the limiting transform are
needed to dominate the rescaled transform for all large N. -/
theorem CommonScaling.transform (h : CommonScaling) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) :
    ∃ (c : ℝ → ℤ → ℝ) (F : ℝ → ℝ), Thermodynamic q c ∧
      Continuous F ∧ Function.Even F ∧ (∀ k, |F k| ≤ 1) ∧
      (∀ k, Tendsto (fun N => rescaled c N k) atTop (𝓝 (F k))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in atTop, ∀ k, |k| ≤ 10^5 → |rescaled c N k - F k| < ε) ∧
      (∀ᶠ N : ℝ in atTop, ∀ k, |rescaled c N k| ≤ 1+k^2) := by
  obtain ⟨c,G,hc,hC,hE,_,hb,⟨a,C,ha,hC₀,he⟩,_⟩ := h d hd
  have hz : Tendsto (fun N : ℝ => C*N^(-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul C
  refine ⟨c,fun k => 1-k^2*G k,hc q hh hn ht,by fun_prop,?_,hb,?_,?_,?_⟩
  · intro k
    simp only [neg_sq, hE k]
  · intro k
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (g := fun N : ℝ => k^2 * (C*N^(-a))) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [he] with N hN
      rw [Real.norm_eq_abs]
      exact hN k
    · simpa only [mul_zero] using hz.const_mul (k^2)
  · intro ε hε
    have htend : Tendsto (fun N : ℝ => ((10:ℝ)^5)^2 * (C*N^(-a))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hz.const_mul (((10:ℝ)^5)^2)
    filter_upwards [he,htend.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with N hN h₁ hpos
    intro k hk
    have hk' := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hk'
    exact (hN k).trans_lt ((mul_le_mul_of_nonneg_right hk' (by positivity)).trans_lt h₁)
  filter_upwards [he,hz.eventually (gt_mem_nhds zero_lt_one)] with N hN h₁
  intro k
  have hu : |rescaled c N k - (1-k^2*G k)| ≤ k^2 :=
    (hN k).trans (mul_le_of_le_one_right (sq_nonneg _) h₁.le)
  have htri := abs_sub_le (rescaled c N k) (1-k^2*G k) 0
  rw [sub_zero, sub_zero] at htri
  linarith only [htri, hu, hb k]

end Kpz.Headline
