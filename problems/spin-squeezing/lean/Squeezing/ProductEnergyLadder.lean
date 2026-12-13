module

public import Squeezing.ProductEnergyMesh
public import Squeezing.QuarticThermalRank

@[expose] public section

/-!
# Gaussian weights along charge ladders

Normalize the raising intensities. Every interior row then has unit
mass, every column has mass at most one, and a nonzero transition
raises the charge by one. Summing a bounded increasing function of
charge along these edges reduces an axial Gaussian sum to a comparison
at the highest levels, for even and odd system sizes alike.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open Axial

variable {N : ℕ} {v : ℝ} {ι : Type*} [Fintype ι] {E m r : ι → ℝ}

theorem sum_along (d : Entries E m r) (f g : ι → ℝ) (a : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i j, d.normalize.p i j ≠ 0 → g i = f j)
    (ht : ∀ i, r i = 0 → g i ≤ a i) :
    ∑ i, (g i-f i) ≤ ∑ i, a i := by
  let P := d.normalize.p
  have hu (i j : ι) : P i j*g i = P i j*f j := by
    by_cases h : P i j = 0
    · rw [h,zero_mul,zero_mul]
    rw [he i j h]
  have hs : ∑ i, (∑ j, P i j)*g i = ∑ j, (∑ i, P i j)*f j := by
    simp_rw [Finset.sum_mul,hu]
    exact Finset.sum_comm
  have hc : ∑ j, (∑ i, P i j)*f j ≤ ∑ j, f j := by
    refine Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hf j) ?_
    rcases d.normalize.col j with h|⟨h,_⟩
    · exact h.le
    exact h.le.trans zero_le_one
  have hr : ∑ i, g i ≤ ∑ i, (a i + (∑ j, P i j)*g i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : r i = 0
    · exact (ht i h).trans (le_add_of_nonneg_right (mul_nonneg
        (Finset.sum_nonneg fun j _ => d.normalize.nonneg i j) (hg i)))
    have hp : ∑ j, P i j = 1 := by
      change ∑ j, d.a i j / r i = 1
      rw [←Finset.sum_div,d.row,div_self h]
    rw [hp,one_mul]
    exact le_add_of_nonneg_left (ha i)
  rw [Finset.sum_add_distrib,hs] at hr
  rw [Finset.sum_sub_distrib,sub_le_iff_le_add]
  exact hr.trans (add_le_add_right hc _)

def cutoff (N : ℕ) (v m : ℝ) :=
  (4*(1+1/v)*steps N)*(1-ramp (-m/(steps N:ℝ)))

def axialBound (N : ℕ) (v : ℝ) := 8*(1+1/v)*steps N

theorem cutoff_bounds (N : ℕ) (hv : 0 < v) (m : ℝ) :
    0 ≤ cutoff N v m ∧ cutoff N v m ≤ axialBound N v := by
  obtain ⟨hl,hu⟩ := abs_le.mp (ramp_bound (-m/(steps N:ℝ)))
  have hp : 0 ≤ 4*(1+1/v)*steps N := by positivity
  rw [cutoff,axialBound]
  exact ⟨mul_nonneg hp (sub_nonneg.mpr hu),
    (mul_le_mul_of_nonneg_left (by linarith only [hl] :
      1-ramp (-m/(steps N:ℝ)) ≤ 2) hp).trans_eq (by ring)⟩

theorem axial_step (hN : 0 < N) (hv : 0 < v) (m : ℝ) :
    Real.exp (-(v*m^2/N)) ≤ cutoff N v m - cutoff N v (m-1) := by
  let x := -m/(steps N:ℝ)
  have hs := steps_pos N
  have hu : 1/(steps N:ℝ) ≤ 1 := (div_le_one hs).mpr (by unfold steps; simp)
  have h₁ : v*x^2 ≤ v*m^2/N := by
    rw [show x^2 = m^2/(steps N:ℝ)^2 by unfold x; rw [div_pow,neg_sq],
      ←mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (steps_lower N).le
  apply (Real.exp_le_exp.mpr (neg_le_neg h₁)).trans
  apply (gaussian_le hv x).trans
  have h₂ := mul_le_mul_of_nonneg_left
    (ramp_difference x (one_div_pos.mpr hs) hu) (show 0 ≤ (1+1/v)*steps N by positivity)
  rw [cutoff,cutoff,show -(m-1)/(steps N:ℝ) = x + 1/(steps N:ℝ) by
    unfold x; ring]
  change _ ≤ _*(1-ramp x)-_
  convert h₂ using 1
  · field_simp
  ring

theorem gaussian_ladder (d : Entries E m r) (hN : 0 < N) (hv : 0 < v)
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (he : ∀ i j, d.normalize.p i j ≠ 0 → w i = w j)
    (ht : ∀ i, r i = 0 → w i ≤ a i) :
    ∑ i, w i*Real.exp (-(v*(m i)^2/N)) ≤ axialBound N v * ∑ i, a i := by
  rw [Finset.mul_sum]
  apply le_trans _ (sum_along d (fun i => w i*cutoff N v (m i-1))
    (fun i => w i*cutoff N v (m i)) _
    (fun i => mul_nonneg (hw i) (cutoff_bounds N hv _).1)
    (fun i => mul_nonneg (hw i) (cutoff_bounds N hv _).1)
    (fun i => mul_nonneg (by unfold axialBound; positivity) (ha i)) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (axial_step hN hv _) (hw i)
  · intro i j h
    rw [he i j h,d.normalize.step i j h,add_sub_cancel_right]
  intro i hi
  rw [mul_comm (w i)]
  exact mul_le_mul (cutoff_bounds N hv _).2 (ht i hi) (hw i) (by unfold axialBound; positivity)

end Squeezing.ProductEnergy
