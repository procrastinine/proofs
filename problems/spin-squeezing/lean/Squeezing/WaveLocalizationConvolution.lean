module

public import Squeezing.WaveLocalizationBonds

@[expose] public section

/-!
# Convolution bounds for algebraic tails
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset


open DiffuseSpin (Schur)
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
variable {C D d s θ L M : ℝ}

def conv (A : ι → κ → ℝ) (B : κ → α → ℝ) (i : ι) (j : α) := ∑ k, A i k*B k j

theorem schur_conv {A : ι → κ → ℝ} {B : κ → α → ℝ}
    (ha : Schur A C) (hb : Schur B D) : Schur (conv A B) (C*D) := by
  refine ⟨mul_nonneg ha.positive hb.positive,fun i j =>
    sum_nonneg (fun k _ => mul_nonneg (ha.nonneg i k) (hb.nonneg k j)),?_,?_⟩
  · intro i
    unfold conv
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ha.row i) hb.positive)
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.row k) (ha.nonneg i k)
  intro j
  unfold conv
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.column j) ha.positive)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (ha.column k) (hb.nonneg k j)

theorem schur_bound {A : ι → κ → ℝ} {B : ι → κ → ℝ} (ha : Schur A C)
    (hd : 0 ≤ D) (hb : ∀ i j, 0 ≤ B i j) (h : ∀ i j, B i j ≤ D*A i j) :
    Schur B (D*C) := by
  refine ⟨mul_nonneg hd ha.positive,hb,?_,?_⟩
  · intro i
    apply (sum_le_sum fun j _ => h i j).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.row i) hd
  intro j
  apply (sum_le_sum fun i _ => h i j).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (ha.column j) hd

variable [PseudoMetricSpace ι]

omit [Fintype ι] in
theorem kernel_pos (s : ℝ) (i j : ι) : 0 < kernel s i j :=
  Real.rpow_pos_of_pos (radius_pos le_rfl j i) _

omit [Fintype ι] in
theorem kernel_half (hs : 0 ≤ s) (x y i j : ι) (h : radius 1 j i ≤ 2*radius 1 y x) :
    kernel s x y ≤ 2^s*kernel s i j := by
  have hh := Real.rpow_le_rpow_of_nonpos (radius_pos le_rfl j i) h (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (radius_pos le_rfl y x).le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_inv_mul,div_le_iff₀ (by positivity),
    mul_comm _ ((2:ℝ)^s)] at hh
  exact hh

omit [Fintype ι] in
theorem kernel_three (hs : 0 ≤ s) (i j k : ι) :
    kernel s i k*kernel s k j ≤ 2^s*kernel s i j*(kernel s i k+kernel s k j) := by
  have he := (radius_dist 1 j i k).trans
    (add_le_add_right (show dist i k ≤ radius 1 k i from le_max_right _ _) _)
  have hp := mul_nonneg (by positivity : (0:ℝ) ≤ 2^s) (kernel_nonneg s i j)
  rcases le_total (radius 1 k i) (radius 1 j k) with h|h
  · rw [mul_comm]
    exact mul_le_mul (kernel_half hs k j i j (by linarith only [he,h]))
      (le_add_of_nonneg_right (kernel_nonneg s k j)) (kernel_nonneg _ _ _) hp
  exact mul_le_mul (kernel_half hs i k i j (by linarith only [he,h]))
    (le_add_of_nonneg_left (kernel_nonneg s i k)) (kernel_nonneg _ _ _) hp

def convolution (C d s : ℝ) := 2^s*(2*volume C d s)

theorem convolution_nonneg (hc : 0 ≤ C) (hs : d < s) : 0 ≤ convolution C d s :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (volume_nonneg hc hs))

theorem Growth.convolve (g : Growth ι C d) (hs : d < s) (i j : ι) :
    conv (kernel s) (kernel s) i j ≤ convolution C d s*kernel s i j := by
  apply (sum_le_sum fun k _ => kernel_three (g.degree.trans hs.le) i j k).trans
  rw [←mul_sum,sum_add_distrib,convolution,mul_right_comm _ (2*volume C d s),two_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((g.schur hs).row i) ((g.schur hs).column j))
    (mul_nonneg (by positivity) (kernel_nonneg _ _ _))

theorem Growth.product (g : Growth ι C d) (hs : d < s) {A B : ι → ι → ℝ}
    (hl : 0 ≤ L) (hm : 0 ≤ M) (ha : ∀ i j, |A i j| ≤ L*kernel s i j)
    (hb : ∀ i j, |B i j| ≤ M*kernel s i j) (i j : ι) :
    |conv A B i j| ≤ L*M*convolution C d s*kernel s i j := by
  rw [mul_assoc (L*M)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.convolve hs i j) (mul_nonneg hl hm))
  rw [conv,mul_sum]
  apply sum_le_sum
  intro k _
  rw [abs_mul,mul_mul_mul_comm L]
  exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) (mul_nonneg hl (kernel_nonneg _ _ _))

end Squeezing.WaveLocalization
