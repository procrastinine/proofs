import Kpz.ThermalFlow.MagnonPlane

/-!
# Exact dispersion recursion

The operator on one-flip states is a finite sum of translations.
The displacement in a boost is therefore an ordinary derivative
of its Fourier multiplier. This gives a real analytic dispersion
at all momenta, with no limit of derivatives taken in the volume.
-/

noncomputable section

open Finset Kpz.Fibre Kpz.ThermalHierarchy

namespace Kpz.Yangian.Magnon

variable {κ k : ℝ} {n : ℕ} {c : Flows}


lemma kernel_derivative {u : ℝ → ℤ → ℂ} {v : ℤ → ℂ}
    (hu : ∀ s, HasDerivAt (fun y => u y s) (v s) k) :
    HasDerivAt (fun y => kernel κ n (u y)) (kernel κ n v) k := by
  induction n generalizing u v with
  | zero =>
    simp only [kernel_zero,laplace_apply,smul_eq_mul]
    exact (((hu _).sub (hu _)).add ((hu _).sub (hu _))).const_mul _
  | succ n ih =>
    have h := ih (u:=fun y => step (u y)) (v:=step v)
      (fun s => (((hu (s+1)).sub (hu s)).add ((hu (s-1)).sub (hu s))).const_mul (s:ℂ))
    exact h.const_mul _

lemma phase_derivative (k : ℝ) (s : ℤ) :
    HasDerivAt (fun y => ph y s) (Complex.I * (s:ℂ) * ph k s) k := by
  have hd := ((((hasDerivAt_id' k).ofReal_comp).mul_const (s:ℂ)).mul_const Complex.I).cexp
  simpa [ph,mul_assoc,mul_comm,mul_left_comm] using hd

lemma phase_laplace (k : ℝ) (s : ℤ) :
    laplace s (ph k) = (2*((Real.cos k:ℂ)-1)) * ph k s := by
  have he : ph k 1 + ph k (-1) = 2 * (Real.cos k:ℂ) := by
    rw [Complex.ofReal_cos,Complex.cos]
    simp only [ph,Int.cast_one,Int.cast_neg,mul_one,mul_neg,neg_mul]
    ring
  rw [laplace_apply,sub_eq_add_neg s,ph_add,ph_add,
    show 2*((Real.cos k:ℂ)-1) = ph k 1 + ph k (-1) - 2 by rw [he]; ring]
  ring

theorem symbol_zero (κ k : ℝ) :
    symbol κ 0 k = ((-2 * κ * (1 - Real.cos k):ℝ) : ℂ) := by
  rw [symbol,kernel_zero,phase_laplace,ph_zero,smul_eq_mul]
  push_cast
  ring

theorem symbol_succ (κ : ℝ) (n : ℕ) (k : ℝ) :
    symbol κ (n+1) k = ((2 * κ * (1 - Real.cos k):ℝ):ℂ) * deriv (symbol κ n) k := by
  let v := fun s : ℤ => Complex.I * (s:ℂ) * ph k s
  have hd : HasDerivAt (symbol κ n) (kernel κ n v) k :=
    kernel_derivative (u:=ph) (phase_derivative k)
  have he : step (ph k) = (-(2*((Real.cos k:ℂ)-1))*Complex.I) • v := by
    funext s
    rw [step_apply,phase_laplace,Pi.smul_apply]
    dsimp only [v,smul_eq_mul]
    linear_combination (2*((Real.cos k:ℂ)-1) * (s:ℂ) * ph k s) * Complex.I_mul_I
  rw [hd.deriv,symbol,kernel_succ,he,map_smul,smul_smul,smul_eq_mul]
  push_cast
  linear_combination (2*(κ:ℂ)*(Complex.cos (k:ℂ)-1)*kernel κ n v) * Complex.I_mul_I

/-- The real one-magnon energy of the nth flow, indexed from zero
for exchange. -/
def band (κ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun k => -2 * κ * (1 - Real.cos k)
  | n+1 => fun k => 2 * κ * (1 - Real.cos k) * deriv (band κ n) k

theorem analytic_band (κ : ℝ) (n : ℕ) (k : ℝ) : AnalyticAt ℝ (band κ n) k := by
  induction n with
  | zero => rw [band]; fun_prop
  | succ n ih =>
    rw [band]
    exact (analyticAt_const.mul (analyticAt_const.sub Real.analyticAt_cos)).mul ih.deriv

theorem symbol_eq (κ : ℝ) (n : ℕ) :
    symbol κ n = fun k => (band κ n k : ℂ) := by
  induction n with
  | zero => exact funext (symbol_zero κ)
  | succ n ih =>
    ext k : 1
    rw [symbol_succ,ih,((analytic_band κ n k).differentiableAt.hasDerivAt.ofReal_comp).deriv,
      band]
    simp only [Complex.ofReal_mul]

def dispersion (κ : ℝ) (c : Flows) (k : ℝ) : ℝ :=
  ∑ n ∈ c.support, c n * band κ n k

theorem energy_eq (κ : ℝ) (c : Flows) (k : ℝ) :
    energy κ c k = (dispersion κ c k : ℂ) := by
  simp only [energy,dispersion,symbol_eq,Complex.ofReal_sum,Complex.ofReal_mul]

end Kpz.Yangian.Magnon
