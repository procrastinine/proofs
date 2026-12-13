module

public import Squeezing.DisorderedCrossing

@[expose] public section

/-!
# The stationary temperature of one exchange cell

At a stationary point of the single-cell partition function, the
noninteracting energy has zero mean for every number of cells. Its
second moment is then exactly additive. The same temperature will work
for the interacting energy density without any rescaling of the couplings.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators

variable {ι : Type*} [Fintype ι] {E : ι → ℝ} {Z : ℝ → ℝ} {β : ℝ} {n : ℕ}

omit [Fintype ι] in
theorem weight_derivative (E : ι → ℝ) (β : ℝ) (i : ι) :
    HasDerivAt (fun t => weights E t i) (weights E β i * (-E i)) β := by
  simpa only [weights,Pi.neg_apply,neg_mul,one_mul,id_eq] using
    (((hasDerivAt_id β).neg.mul_const (E i)).exp)

theorem partition_derivative (h : ∀ t, (∑ i, weights E t i) = Z t) (β : ℝ) :
    HasDerivAt Z (∑ i, weights E β i * (-E i)) β := by
  rw [←funext h]
  exact HasDerivAt.fun_sum fun i _ => weight_derivative E β i

theorem partition_second (h : ∀ t, (∑ i, weights E t i) = Z t) (β : ℝ) :
    HasDerivAt (deriv Z) (∑ i, weights E β i * E i^2) β := by
  rw [show deriv Z = _ from funext (fun t => (partition_derivative h t).deriv)]
  apply HasDerivAt.fun_sum
  intro i _
  rw [show weights E β i * E i^2 = weights E β i * (-E i) * (-E i) by ring]
  exact (weight_derivative E β i).mul_const _

theorem cell_derivative (β : ℝ) :
    HasDerivAt cellZ (deriv cellZ β) β ∧
    HasDerivAt (deriv cellZ) (deriv (deriv cellZ) β) β := by
  obtain ⟨_,E,_,_,_,hs⟩ := cell_statistics
  have hz : ∀ t, (∑ i, weights E t i) = cellZ t := fun t => (hs t).1
  exact ⟨(partition_derivative hz β).differentiableAt.hasDerivAt,
    (partition_second hz β).differentiableAt.hasDerivAt⟩

theorem stationary : ∃ β ∈ Set.Ioo (1/64:ℝ) 1, deriv cellZ β = 0 := by
  have hc : Continuous cellZ := continuous_iff_continuousAt.mpr fun t =>
    (cell_derivative t).1.continuousAt
  obtain ⟨β,hβ,h⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1/64:ℝ) ≤ 1)) hc.continuousOn
  have hu : cellZ β ≤ 169/12 :=
    le_trans (h (show (1/8:ℝ) ∈ Set.Icc (1/64:ℝ) 1 by constructor <;> norm_num)) cell_mid
  have hl : 1/64 < β := hβ.1.lt_of_ne fun he => by
    rw [←he] at hu
    linarith only [hu,cell_hot]
  have hr : β < 1 := hβ.2.lt_of_ne fun he => by
    rw [he] at hu
    linarith only [hu,cell_cold]
  exact ⟨β,⟨hl,hr⟩,(h.isLocalMin (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero
    (cell_derivative β).1⟩

theorem cellZ_pos (β : ℝ) : 0 < cellZ β := by unfold cellZ bondZ; positivity

def curvature (β : ℝ) := deriv (deriv cellZ) β / cellZ β

theorem curvature_nonnegative (β : ℝ) : 0 ≤ curvature β := by
  obtain ⟨_,E,_,_,_,hs⟩ := cell_statistics
  have hz : ∀ t, (∑ i, weights E t i) = cellZ t := fun t => (hs t).1
  rw [curvature,(partition_second hz β).deriv]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg
    (Real.exp_pos _).le (sq_nonneg _))) (cellZ_pos β).le

theorem energy_mean (h : ∀ t, (∑ i, weights E t i) = cellZ t ^ n)
    (hs : deriv cellZ β = 0) : (∑ i, weights E β i * E i) = 0 := by
  have he := (partition_derivative h β).unique ((cell_derivative β).1.pow n)
  rw [hs,mul_zero] at he
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_eq_zero] using he

theorem energy_variance (h : ∀ t, (∑ i, weights E t i) = cellZ t ^ n)
    (hs : deriv cellZ β = 0) (hn : 0 < n) :
    (∑ i, weights E β i * E i^2) = n * curvature β * cellZ β ^ n := by
  have hf : deriv (fun t => cellZ t ^ n) =
      (fun t => (n:ℝ) * cellZ t^(n-1) * deriv cellZ t) :=
    funext fun t => ((cell_derivative t).1.pow n).deriv
  have hd := partition_second h β
  rw [hf] at hd
  have he := hd.unique ((((cell_derivative β).1.pow (n-1)).const_mul (n:ℝ)).fun_mul
    (cell_derivative β).2)
  rw [hs,mul_zero,zero_add] at he
  rw [he,Pi.pow_apply,curvature,show cellZ β^n = cellZ β^(n-1)*cellZ β by
    rw [←pow_succ,Nat.sub_add_cancel hn]]
  have hp := cellZ_pos β
  field_simp

end Squeezing.Disordered
