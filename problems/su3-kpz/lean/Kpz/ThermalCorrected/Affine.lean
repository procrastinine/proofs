import Kpz.ThermalState.BlockPressure
import Kpz.ThermalHierarchy.Partition
import Kpz.ThermalState.Embedding

/-!
# Open chains along real and complex affine lines

For real parameters the bond remains Hermitian. A complex perturbation
still gives an entire partition function with a uniform exponential
growth estimate. The two bonds need not commute.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalHierarchy Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
namespace Kpz.ThermalState

variable {d : ℕ} [NeZero d] (η θ : Bond d)

def affineBond (x : ℝ) : Bond d :=
  Bond.ofHerm (η.h + x • θ.h) (by
    rw [conjTranspose_add,conjTranspose_smul,star_trivial,η.herm,θ.herm])

theorem affineBond_h (x : ℝ) : (affineBond η θ x).h = η.h + x • θ.h := rfl

theorem affineBond_HZ (x : ℝ) (a : ℤ) (b : ℕ) :
    (affineBond η θ x).HZ a b = η.HZ a b + (x:ℂ) • θ.HZ a b := by
  unfold Bond.HZ
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold Bond.bondF
  split
  · rw [affineBond_h, ← Complex.coe_smul x θ.h, map_add, map_smul]
  · rw [smul_zero, add_zero]

theorem affineBond_cost {x : ℝ} (hx : |x| ≤ 1) :
    ‖(affineBond η θ x).h‖ ≤ ‖η.h‖ + ‖θ.h‖ := by
  rw [affineBond_h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem open_norm (n : ℕ) : ‖η.HZ 0 (n+1)‖ ≤ n * ‖η.h‖ := by
  rw [HZ_all]
  simpa using bondEnergy_norm η (univ : Finset (Fin n))

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

theorem partition_ratio_cost {H : Matrix α α ℂ} (hh : Hᴴ = H) (K : Matrix α α ℂ) :
    ‖partition K 1 / partition H 1‖ ≤ Real.exp (‖H‖+‖K‖) := by
  have he : partition K 1 / partition H 1 = gibbs H 1 (weight H (-1) * weight K 1) := by
    rw [gibbs, ← Matrix.mul_assoc, weight_mul_neg, Matrix.one_mul]
    rfl
  rw [he, Real.exp_add]
  refine (norm_gibbs_le _ _ _ hh).trans ((norm_mul_le _ _).trans ?_)
  simp only [weight, neg_smul, one_smul, neg_neg]
  exact mul_le_mul (Kpz.Experiment.norm_exp_le _)
    (by simpa only [norm_neg] using Kpz.Experiment.norm_exp_le (-K))
    (norm_nonneg _) (Real.exp_pos _).le

theorem ratio_real {H K : Matrix α α ℂ} (hh : Hᴴ = H) (hk : Kᴴ = K) :
    partition K 1 / partition H 1 = ((partition K 1).re / (partition H 1).re : ℝ) ∧
      0 < (partition K 1).re / (partition H 1).re := by
  refine ⟨?_, div_pos (partition_pos K 1 hk) (partition_pos H 1 hh)⟩
  rw [Complex.ofReal_div]
  congr 1 <;> apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im,
    partition_im K 1 hk, partition_im H 1 hh]

theorem shifted_log_cost {H W : Matrix α α ℂ} (hh : Hᴴ = H) (hw : Wᴴ = W)
    {x : ℝ} (hx : |x| ≤ 1) :
    Real.log (partition (H + x • W) 1).re - Real.log (partition H 1).re ≤
      |x| * (‖H‖ + ‖H‖ + ‖W‖) := by
  let y := x / |x|
  have hy : |y| ≤ 1 := by
    by_cases h : x = 0
    · simp [y, h]
    · simp [y, abs_div, div_self (abs_ne_zero.mpr h)]
  have he : |x| * y = x := by
    by_cases h : x = 0
    · simp [h]
    · exact mul_div_cancel₀ x (abs_ne_zero.mpr h)
  let K := H + y • W
  have hk : Kᴴ = K := by
    rw [show K = H + y • W from rfl, conjTranspose_add, conjTranspose_smul,
      star_trivial, hh, hw]
  have h₁ : ‖K‖ ≤ ‖H‖+‖W‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  obtain ⟨hu,hv⟩ := ratio_real hh hk
  have ha := partition_ratio_cost hh K
  rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at ha
  have h₂ := Real.log_le_log hv ha
  rw [Real.log_div (partition_pos K 1 hk).ne' (partition_pos H 1 hh).ne',
    Real.log_exp] at h₂
  have h₃ := log_partition hh hk (sub_nonneg.mpr hx) (abs_nonneg x) (sub_add_cancel _ _)
  have e : (1-|x|) • H + |x| • K = H+x • W := by
    unfold K
    rw [smul_add, smul_smul, he, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [e] at h₃
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show Real.log (partition K 1).re - Real.log (partition H 1).re ≤ ‖H‖ + ‖H‖ + ‖W‖ by
      linarith only [h₁,h₂]) (abs_nonneg x))
  linarith only [h₃]

theorem shifted_ratio_cost {H W : Matrix α α ℂ} (hh : Hᴴ = H) (hw : Wᴴ = W)
    {x : ℝ} (hx : |x| ≤ 1) :
    ‖partition (H + (x:ℂ) • W) 1 / partition H 1‖ ≤
      Real.exp (|x| * (‖H‖ + ‖H‖ + ‖W‖)) := by
  have hk : (H + x • W)ᴴ = H + x • W := by
    rw [conjTranspose_add, conjTranspose_smul, star_trivial, hh, hw]
  obtain ⟨hu,hv⟩ := ratio_real hh hk
  rw [Complex.coe_smul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv,
    ← Real.log_le_log_iff hv (Real.exp_pos _), Real.log_exp,
    Real.log_div (partition_pos _ 1 hk).ne' (partition_pos H 1 hh).ne']
  exact shifted_log_cost hh hw hx

end Kpz.ThermalState

