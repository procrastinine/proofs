module

public import Quench.Thermal.Crossing.Control

/-!
# A common boundary value with a uniform bound on every smaller strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

variable {V : ℝ → ℂ → ℂ} {F : ℕ → ℝ → ℂ → ℂ} {θ : ℝ}

namespace RotatedTraces

variable (H : RotatedTraces F V)
include H

theorem bounded_limit (ha : a ∈ Set.Ioo 0 π) :
    ∃ r M : ℝ, r ∈ Set.Ioc 0 1 ∧ 0 < M ∧ ∀ θ z, |z.im| + |π-θ| ≤ a → |z.re| ≤ r →
      Tendsto (fun n => F n θ z) atTop (𝓝 (extended F θ z)) ∧
      ‖extended F θ z‖ ≤ M ∧ ∀ n : ℕ, ‖F n θ z‖ ≤ M := by
  obtain ⟨r,B,q,hr,hB,hq,hq',hg⟩ := H.geometric ha
  obtain ⟨C,hC,h⟩ := H.growth a ha
  have hd : 0 < 1-q := sub_pos.mpr hq'
  let D := B/(1-q)
  have hp : 0 < D := div_pos hB hd
  refine ⟨r,C+D+D,hr,by positivity,?_⟩
  intro θ z ha' hz
  have he := hg θ z ha' hz
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq' he)
  have hx (n : ℕ) : dist (F n θ z) w ≤ D := by
    refine (dist_le_of_le_geometric_of_tendsto _ _ hq' he hw n).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hB.le (pow_le_one₀ hq.le hq'.le)) hd.le
  have h₀ : ‖F 0 θ z‖ ≤ C := by simpa using h 0 θ z ha' (hz.trans hr.2)
  have h₁ : ‖w‖ ≤ C+D := by
    have hh := hx 0
    rw [dist_comm,dist_eq_norm] at hh
    exact (norm_le_norm_sub_add w (F 0 θ z)).trans (by linarith)
  rw [extended,hw.limUnder_eq]
  refine ⟨hw,h₁.trans (le_add_of_nonneg_right hp.le),fun n => ?_⟩
  have hh := hx n
  rw [dist_eq_norm] at hh
  exact (norm_le_norm_sub_add (F n θ z) w).trans (by linarith)

theorem agrees_both (hz : |z.im| + |π-θ| < π) (hx : |z.re| ∈ Set.Ioc 0 1) :
    extended F θ z = V θ (if 0 < z.re then z else -z) := by
  obtain ⟨d,hd,he⟩ := H.exterior
  obtain ⟨B,hB,h⟩ := he |z.re| hx
  have hh : Tendsto (fun n : ℕ => B * Real.exp (-d*n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hd)).const_mul B
  have hf : Tendsto (fun n => F n θ z) atTop (𝓝 (V θ (if 0 < z.re then z else -z))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh)
    rw [dist_eq_norm]
    exact h n θ z hz rfl
  exact hf.limUnder_eq

theorem agrees (hz : |z.im| + |π-θ| < π) (hx : z.re ∈ Set.Ioc 0 1) :
    extended F θ z = V θ z := by
  simpa only [ite_eq_left hx.1] using H.agrees_both hz (by rwa [abs_of_pos hx.1])

theorem axis (ht : |t| + |π-θ| < π) :
    (extended F θ (t*I)).im = 0 ∧ 0 ≤ (extended F θ (t*I)).re := by
  obtain ⟨a,ha,hp⟩ := exists_between ht
  obtain ⟨r,_,hr,_,h⟩ := H.bounded_limit
    (show a ∈ Set.Ioo 0 π from ⟨(add_nonneg (abs_nonneg _) (abs_nonneg _)).trans_lt ha,hp⟩)
  have hs := (h θ (t*I) (by simpa using ha.le) (by simpa using hr.1.le)).1
  exact ⟨tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hs)
    (tendsto_const_nhds.congr fun n => (H.positive n θ t ht).1.symm),
    ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hs)
      (.of_forall fun n => (H.positive n θ t ht).2)⟩

end RotatedTraces

end Quench.Thermal
end
