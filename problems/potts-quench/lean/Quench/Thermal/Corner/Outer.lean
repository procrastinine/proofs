module

public import Quench.Thermal.Corner.Kernel

/-!
# Uniform bounds on the sides away from the corner
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

def farEdges := {z : ℂ | z ∈ box 0 1 0 1 ∧ (z.re = 1 ∨ z.im = 1)}

theorem compact_edges : IsCompact farEdges := by
  have hc : IsCompact (box 0 1 0 1) := isCompact_iff_isClosed_bounded.mpr ⟨closed,bounded⟩
  exact hc.inter_right ((isClosed_eq continuous_re continuous_const).union
    (isClosed_eq continuous_im continuous_const))

theorem Data.far (h : Data K H) : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ farEdges, ‖K z‖ ≤ M := by
  have hc : ContinuousOn K farEdges := by
    rintro z ⟨⟨h₁,h₂,h₃,h₄⟩,he⟩
    refine (h.hol z ?_).continuousAt.continuousWithinAt
    rcases lt_or_eq_of_le h₃ with hy|hy
    · exact .inl hy
    exact .inr ⟨hy.symm,by rcases he with hx|hx <;> linarith,h₂⟩
  obtain ⟨M,hM⟩ := compact_edges.exists_bound_of_continuousOn hc
  exact ⟨max 1 M,lt_max_of_lt_left one_pos,fun z hz => le_max_of_le_right (hM z hz)⟩

theorem shifted_norm (hz : z ∈ farEdges) (he : 0 ≤ ε) : 1 ≤ ‖z+ε‖ := by
  rcases hz.2 with hx|hy
  · refine le_trans ?_ (abs_re_le_norm _)
    rw [add_re,hx,ofReal_re]
    exact (le_add_of_nonneg_right he).trans (le_abs_self _)
  refine le_trans ?_ (abs_im_le_norm _)
  simp [hy]

theorem kernel_outer (hs : s ≤ 5) (hp : p ≤ s) (hd : δ ∈ Set.Icc 0 1) (he : 0 < ε)
    (hz : z ∈ farEdges) : ‖kernel δ ε s p z‖ ≤ 81 := by
  have h₀ : 1 ≤ ‖z‖ := by simpa using shifted_norm hz (le_refl (0:ℝ))
  have h₁ : ‖z‖ ≤ 2 := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg hz.1.1,abs_of_nonneg hz.1.2.2.1]
    linarith [hz.1.2.1,hz.1.2.2.2]
  have h₂ : ‖z-δ‖ ≤ 3 := by
    have hm := norm_sub_le z (δ:ℂ)
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1] at hm
    linarith [hd.2]
  rw [kernel,norm_mul,norm_mul,norm_cpow_real,norm_cpow_real,norm_pow]
  refine (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (shifted_norm hz he.le) (sub_nonpos.mpr hp))).trans ?_
  exact (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h₀ (sub_nonpos.mpr hs))).trans
    ((pow_le_pow_left₀ (norm_nonneg _) h₂ 4).trans_eq (by norm_num))

theorem Data.outer (h : Data K H) (hs : s ≤ 5) (hp : p ≤ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ ∈ Set.Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∀ z ∈ farEdges, ‖test K δ ε s p z‖ ≤ M := by
  obtain ⟨M,hM,hK⟩ := h.far
  refine ⟨81*M,by positivity,?_⟩
  intro δ hd ε he z hz
  rw [test,norm_mul]
  exact mul_le_mul (kernel_outer hs hp hd he hz) (hK z hz) (norm_nonneg _) (by norm_num)

end Quench.Thermal.Corner
end
