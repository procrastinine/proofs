module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Uniqueness of spectral coefficients from large inverse temperatures

For any family of distinct real energies with finite lower sets, an
absolutely convergent thermal transform determines all its coefficients.
The coefficients may take values in a Banach space.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset Real
namespace Quench.Potts

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {e : α → ℝ} {u : α → E}

theorem first_term (a : α) (h : ∀ b, b ≠ a → u b ≠ 0 → e a < e b)
    (hs : Summable (fun b => ‖exp (-e b) • u b‖)) :
    Tendsto (fun t : ℝ => exp (t * e a) • ∑' b, exp (-t * e b) • u b) atTop (𝓝 (u a)) := by
  classical
  let v (t : ℝ) (b : α) := exp (-t * (e b-e a)) • u b
  let g (b : α) := if b = a then u a else 0
  have he (t : ℝ) : exp (t * e a) • ∑' b, exp (-t * e b) • u b = ∑' b, v t b := by
    rw [← tsum_const_smul'']
    refine tsum_congr fun b => ?_
    rw [smul_smul,← exp_add,show t*e a + -t*e b = -t*(e b-e a) by ring]
  have hg : (∑' b, g b) = u a := by simp [g]
  simp_rw [he]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left (exp (e a))) ?_ ?_
  · intro b
    by_cases hb : b = a
    · subst b
      simp [v,g]
    by_cases hu : u b = 0
    · simp [v,g,hb,hu]
    have ht := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr (h b hb hu)))
    simpa [Function.comp_def,v,g,hb,neg_mul] using ht.smul_const (u b)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  intro b
  by_cases hu : u b = 0
  · simp [v,hu]
  have hb : e a ≤ e b := by
    rcases eq_or_ne b a with rfl|hba
    · exact le_rfl
    exact (h b hba hu).le
  simp only [v,norm_smul,Real.norm_of_nonneg (exp_pos _).le,← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

theorem thermal_injective (he : Function.Injective e)
    (hf : ∀ r, {a | e a ≤ r}.Finite)
    (hs : Summable (fun a => ‖exp (-e a) • u a‖))
    (hz : ∀ᶠ t : ℝ in atTop, (∑' a, exp (-t * e a) • u a) = 0) :
    ∀ a, u a = 0 := by
  classical
  intro a
  by_contra ha
  let s := (hf (e a)).toFinset.filter (fun b => u b ≠ 0)
  have hm (b) : b ∈ s ↔ e b ≤ e a ∧ u b ≠ 0 := by simp [s]
  obtain ⟨c,hc,hl⟩ := exists_min_image s e ⟨a,(hm a).mpr ⟨le_rfl,ha⟩⟩
  have h (b : α) (hb : b ≠ c) (hu : u b ≠ 0) : e c < e b := by
    rcases le_or_gt (e b) (e a) with h'|h'
    · exact lt_of_le_of_ne (hl b ((hm b).mpr ⟨h',hu⟩)) (fun h => hb (he h.symm))
    exact ((hm c).mp hc).1.trans_lt h'
  apply ((hm c).mp hc).2
  exact tendsto_nhds_unique (first_term c h hs) (tendsto_nhds_of_eventually_eq <|
    hz.mono fun t ht => by rw [ht,smul_zero])

end Quench.Potts
end
