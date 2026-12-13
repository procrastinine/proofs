module

public import Mbl.Localization.Entanglement.Exterior
public import Mbl.Localization.Entanglement.FinitePurity

/-!
# Time averages after reassembling the exterior states

The block estimates may use different exceptional sets of times.
We average the weighted sum of fourth powers directly. Consequently
there is no union bound over the two exterior bases.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


namespace Exterior

variable {B C L R : Type*} [Fintype B] [Fintype C] [Fintype L] [Fintype R]
    [DecidableEq C] [DecidableEq R] {T ε K : ℝ}

lemma mean_scale (a : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    mean (fun t => a * f t) T = a * mean f T := by
  rw [mean, mean, smul_eq_mul, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

lemma mean_shift {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) (hT : 0 < T) :
    mean (fun t => f t + a) T = mean f T + a := by
  have h := mean_sub hf (continuous_const (y := -a)) T
  simpa only [mean_const hT, sub_neg_eq_add] using h

lemma fourth_add {a b v : ℝ} (hv : 0 ≤ v) (hle : v ≤ a + b) :
    v^4 ≤ 8*(a^4 + b^4) := by
  refine (pow_le_pow_left₀ hv hle 4).trans ?_
  have h₂ : (a + b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h₄ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  nlinarith [sq_nonneg (a^2-b^2)]

omit [DecidableEq C] in
/-- Weighted fourth moment of the conditional blocks. The weights
need only be fixed in time, with total mass at most one. -/
theorem weighted_mean {w : B → C → ℂ} (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    {F : B → C → ℝ → Matrix L R ℂ} (hf : ∀ b c, Continuous (F b c))
    (hm : ∀ b c, mean (fun t => ‖F b c t‖^4) T ≤ K) (hk : 0 ≤ K) :
    mean (fun t => ∑ b, ∑ c, ‖w b c‖^2 * ‖F b c t‖^4) T ≤ K := by
  have hc (b c) : Continuous (fun t => ‖w b c‖^2 * ‖F b c t‖^4) :=
    continuous_const.mul ((hf b c).norm.pow _)
  rw [mean_finsetSum _ (fun b => continuous_finsetSum _ fun c _ => hc b c)]
  refine le_trans ?_ (mul_le_of_le_one_left hk hw)
  rw [Finset.sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [mean_finsetSum _ (hc b), Finset.sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [mean_scale]
  exact mul_le_mul_of_nonneg_left (hm b c) (sq_nonneg _)

/-- A perturbation of size ε contributes at most 8 ε⁴. The true
state may have a different ambient dimension from the block matrix. -/
theorem fourth_mean {w : B → C → ℂ} (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    {F : B → C → ℝ → Matrix L R ℂ} (hf : ∀ b c, Continuous (F b c))
    (hm : ∀ b c, mean (fun t => ‖F b c t‖^4) T ≤ K) (hk : 0 ≤ K)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ t, 0 ≤ g t) (hT : 0 < T)
    (herr : ∀ t ∈ Set.Icc 0 T, g t ≤ ‖weighted w (fun b c => F b c t)‖ + ε) :
    mean (fun t => (g t)^4) T ≤ 8 * (K + ε^4) := by
  let f := fun t => ∑ b, ∑ c, ‖w b c‖^2 * ‖F b c t‖^4
  have hc : Continuous f := continuous_finsetSum _ fun b _ => continuous_finsetSum _
    fun c _ => continuous_const.mul ((hf b c).norm.pow _)
  have ht (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (g t)^4 ≤ 8*(f t+ε^4) :=
    (fourth_add (hn t) (herr t ht)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (weighted_fourth hw _) le_rfl) (by positivity))
  refine (mean_mono_real (hg.pow _) (continuous_const.mul (hc.add continuous_const))
    hT ht).trans ?_
  change mean (fun t => 8 * (f t+ε^4)) T ≤ _
  rw [mean_scale, mean_shift hc _ hT]
  exact mul_le_mul_of_nonneg_left (add_le_add (weighted_mean hw hf hm hk) le_rfl)
    (by positivity)

end Exterior

end Mbl.Localization.Entanglement
