module

public import Quench.Three.Spin.Strip

/-!
# Analytic continuation of the lattice rotation equality
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Complex

variable {σ : ℝ}

theorem real_interval (hz : |z.im| + |π-θ| < π) :
    0 < θ ∧ θ < 2*π := by
  constructor <;> linarith [abs_nonneg z.im,le_abs_self (π-θ),neg_le_abs (π-θ)]

theorem inside (j : ℕ) (hz : z.re ∈ Set.Ioc 0 1) :
    z.re ∈ Set.Ioo 0 (2*π*period j) :=
  ⟨hz.1,hz.2.trans_lt (by nlinarith [Real.pi_gt_three,period_one j])⟩

namespace Rotatable

variable {v : Weights} (h : Rotatable v w u)
include h

theorem along_analytic (θ : ℝ) (hz : z.re ∈ Set.Ioo 0 (2*π*period j)) :
    AnalyticAt ℂ (along v j θ) z := by
  unfold along
  refine h.direct.analytic (s := fun y => ↑(2*π*period j:ℝ)-y) (t := fun y => y)
    (θ := fun _ => ↑θ) (z := z) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_
  · simpa only [ofReal_im,abs_zero,sub_re,ofReal_re,sub_pos] using hz.2
  simpa using hz.1

theorem glued (hσ : σ = 1 ∨ σ = -1) (hz : |z.im| + |π-θ| < π)
    (hx : z.re ∈ Set.Ioo 0 (2*π*period j)) :
    along v j θ z = across w j θ (σ*z) := by
  let d := π-|π-θ|
  let S := {y : ℂ | 0 < y.re} ∩ {y : ℂ | y.re < 2*π*period j} ∩
    ({y : ℂ | -d < y.im} ∩ {y : ℂ | y.im < d})
  have hc : Convex ℝ S :=
    ((convex_halfSpace_gt reLm.isLinear 0).inter (convex_halfSpace_lt reLm.isLinear _)).inter
      ((convex_halfSpace_gt imLm.isLinear _).inter (convex_halfSpace_lt imLm.isLinear _))
  have hd : |z.im| < d := lt_sub_iff_add_lt.mpr hz
  have hd' : 0 < d := (abs_nonneg _).trans_lt hd
  have ht : Tendsto ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] (↑(1:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => ht (ofReal_injective h)
  have hq : (1:ℝ) < 2*π*period j := by nlinarith [period_one j,Real.pi_gt_three]
  have h₀ : (↑(1:ℝ):ℂ) ∈ S := by simpa only [S,Set.mem_inter_iff,Set.mem_ofPred_eq,ofReal_re,ofReal_im] using
    (show ((0:ℝ) < 1 ∧ 1 < 2*π*period j) ∧ -d < 0 ∧ 0 < d from
      ⟨⟨one_pos,hq⟩,neg_neg_of_pos hd',hd'⟩)
  have hf : AnalyticOnNhd ℂ (fun y : ℂ => across w j θ (σ*y)) S := by
    intro y hy
    have hi : |y.im| < d := abs_lt.mpr hy.2
    have hs : |((σ:ℂ)*y).im| + |π-θ| < π := by
      rcases hσ with rfl|rfl <;> simpa using (lt_sub_iff_add_lt.mp hi)
    exact (h.across_analytic j hs).comp (f := fun y : ℂ => σ*y) (by fun_prop)
  have hg : AnalyticOnNhd ℂ (along v j θ) S := fun _ hy => h.along_analytic θ hy.1
  refine hg.eqOn_of_preconnected_of_frequently_eq hf hc.isPreconnected h₀ ?_ ⟨hx,abs_lt.mp hd⟩
  have hx' : ∀ᶠ r in 𝓝 (1:ℝ), r ∈ Set.Ioo 0 (2*π*period j) := Ioo_mem_nhds one_pos hq
  refine ht.frequently ((hx'.filter_mono nhdsWithin_le_nhds).frequently.mono ?_)
  intro r hr
  obtain ⟨hθ,hθ'⟩ := real_interval hz
  rw [along,across,← ofReal_sub,← ofReal_mul,← ofReal_div]
  exact h.exchange j _ _ _ hr.1 hr.2 hθ hθ' hσ

theorem exchange_complex (j : ℕ) (hz : |z.im| + |π-θ| < π) (hx : |z.re| ∈ Set.Ioc 0 1) :
    across w j θ z = along v j θ (if 0 < z.re then z else -z) := by
  split_ifs with h₁
  · rw [abs_of_pos h₁] at hx
    simpa using (h.glued (σ := 1) (.inl rfl) hz (inside j hx)).symm
  have he : (-z).re ∈ Set.Ioc 0 1 := by rwa [neg_re,← abs_of_nonpos (le_of_not_gt h₁)]
  have ht : |(-z).im| + |π-θ| < π := by simpa using hz
  simpa using (h.glued (σ := -1) (.inr rfl) ht (inside j he)).symm

end Rotatable

namespace Control

variable (h : Control w u)
include h

theorem along_analytic (θ : ℝ) (hz : z.re ∈ Set.Ioo 0 (2*π*period j)) :
    AnalyticAt ℂ (along (w 0) j θ) z :=
  h.rotatable.along_analytic θ hz

theorem glued (hσ : σ = 1 ∨ σ = -1) (hz : |z.im| + |π-θ| < π)
    (hx : z.re ∈ Set.Ioo 0 (2*π*period j)) :
    along (w 0) j θ z = across w j θ (σ*z) :=
  h.rotatable.glued hσ hz hx

theorem exchange_complex (j : ℕ) (hz : |z.im| + |π-θ| < π) (hx : |z.re| ∈ Set.Ioc 0 1) :
    across w j θ z = along (w 0) j θ (if 0 < z.re then z else -z) :=
  h.rotatable.exchange_complex j hz hx

end Control

end Quench.Potts.Three.Magnetic
end
