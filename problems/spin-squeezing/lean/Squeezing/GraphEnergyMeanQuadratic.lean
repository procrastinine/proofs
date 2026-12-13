module

public import Squeezing.GraphEnergyMeanLevel

@[expose] public section

/-!
# A quadratic upper bound for the change of pressure

The log overlap law bounds either relative entropy by the sum of
the two second moments of the log discrepancy. This yields a useful
dimension-independent second-order estimate without assuming that
the perturbation commutes with the initial Hamiltonian.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open ProductEnergy Ward
variable {N : ℕ} {η ρ A B H T : Op N}

theorem scalar_log_gap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : y = x * Real.exp (-t)) (h₂ : x = y * Real.exp t) :
    x*t+y*(-t) ≤ x*t^2+y*(-t)^2 := by
  rw [neg_sq]
  rcases le_total 0 t with h|h
  · have hh : x*(-t+1) ≤ y := h₁ ▸ mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) hx
    linarith only [mul_le_mul_of_nonneg_right hh h,mul_nonneg hy (sq_nonneg t)]
  have hh : y*(t+1) ≤ x := h₂ ▸ mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hy
  linarith only [mul_le_mul_of_nonpos_right hh h,mul_nonneg hx (sq_nonneg t)]

theorem compare_log (a : Frame η A) (b : Frame ρ B) :
    mean η (A-B) ≤ D₂ η A B^2+D₂ ρ B A^2 := by
  apply (le_add_of_nonneg_right (b.entropy_nonneg a)).trans
  rw [a.first b,b.first a,a.second b,b.second a]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f:=fun j i => b.mass a (j,i) * b.logRatio a (j,i)),
    Finset.sum_comm (f:=fun j i => b.mass a (j,i) * b.logRatio a (j,i)^2)]
  simp only [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hs : b.logRatio a (j,i) = -a.logRatio b (i,j) := by
    rw [Frame.logRatio,Frame.logRatio,neg_sub]
  rw [hs]
  apply scalar_log_gap (a.mass_nonneg b _) (b.mass_nonneg a _)
  · rw [Frame.mass,Frame.mass,mul_comm _ (Real.exp _),←mul_assoc,a.log_swap b,norm_inner_symm]
  rw [show a.logRatio b (i,j) = -b.logRatio a (j,i) by rw [hs,neg_neg],
    Frame.mass,Frame.mass,mul_comm _ (Real.exp _),←mul_assoc,b.log_swap a,norm_inner_symm]

theorem quadratic_shift {c : ℝ} (h : LogShift A B T (-1) c)
    (a : Frame η A) (b : Frame ρ B) :
    c ≤ mean ρ T + 8*‖T‖^2 := by
  obtain ⟨hl,hu⟩ := h.jensen a b
  rw [neg_neg,one_mul] at hl hu
  have hc : |c| ≤ ‖T‖ := abs_le.mpr
    ⟨(abs_le.mp (mean_norm b.density T)).1.trans hl,hu.trans (abs_le.mp (mean_norm a.density T)).2⟩
  have hh {σ : Op N} (d : Density σ) : rms σ (B-A) ≤ 2*‖T‖ := by
    rw [h]
    apply (prepared_add d.positive).trans
    rw [prepared_smul d.positive,prepared_smul d.positive,prepared_one d.trace,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_one,one_mul,mul_one]
    linarith only [hc,prepared_le_norm d.positive d.trace (A:=T)]
  have h₁ : D₂ η A B ≤ 2*‖T‖ := by rw [D₂,rms_swap]; exact hh a.density
  have h₂ : D₂ ρ B A ≤ 2*‖T‖ := hh b.density
  have hx := compare_log b a
  rw [h.average b.trace] at hx
  have hx₁ := pow_le_pow_left₀ (show 0 ≤ D₂ η A B from prepared_nonneg) h₁ 2
  have hx₂ := pow_le_pow_left₀ (show 0 ≤ D₂ ρ B A from prepared_nonneg) h₂ 2
  linarith only [hx,hx₁,hx₂]

theorem quadratic_logZ (h : H.toLinearMap.IsSymmetric) (ht : T.toLinearMap.IsSymmetric) :
    logZ (H+T) (-1) ≤ logZ H (-1) + gibbs H T (-1) + 8*‖T‖^2 := by
  have hs : LogShift (gibbsLog (H+T) (-1)) (gibbsLog H (-1)) T (-1)
      (logZ (H+T) (-1)-logZ H (-1)) := ProductEnergy.shift H T (-1)
  have hh := quadratic_shift (η:=base (H+T) (-1)) (ρ:=base H (-1)) hs
    (gibbsFrame (H:=H+T) (h.add ht) (-1)) (gibbsFrame (H:=H) h (-1))
  rw [base_mean h] at hh
  linarith only [hh]

end Squeezing.GraphEnergy.MeanField
