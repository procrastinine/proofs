module

public import Squeezing.GraphEnergyGaussianTails
public import Squeezing.GraphEnergyGaussianConcentration

@[expose] public section

/-!
# Weighted moments from a single axial source

For every weight between zero and one, the weighted squared charge is
bounded by the mean weight times the pressure cost, up to an inverse
volume term. This applies also to weights correlated with the charge.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal RotationSpectrum

variable {N : ℕ} {P : Mat N} {J Jz β m c z D : ℝ} {w : Magnet N}

def moment (b : w.Frame) (β : ℝ) (k : ℕ) :=
  ∑ i, b.prob β i * charge b i ^ k

theorem moment_nonneg (b : w.Frame) (β : ℝ) :
    0 ≤ moment b β 2 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (b.prob_pos _ _).le (sq_nonneg _)

def cost (D z : ℝ) := (|D|+1)/z

theorem tail_line (hn : 0 < N) (hz : 0 < z) (x y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1)
    {r : ℝ} (hr : Real.log N ≤ r) (hr' : 1 ≤ r) :
    x*y ≤ cost D z*r*y + (step N)^2/z*Real.exp (z*x-D*r) := by
  have hh : (z*x-(|D|+1)*r)*y ≤ Real.exp (z*x-(|D|+1)*r) := by
    rcases le_total 0 (z*x-(|D|+1)*r) with h|h
    · exact (mul_le_of_le_one_right h hy').trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    exact (mul_nonpos_of_nonpos_of_nonneg h hy).trans (Real.exp_pos _).le
  have he : Real.exp (z*x-(|D|+1)*r) ≤ (step N)^2*Real.exp (z*x-D*r) := by
    rw [step_sq,show (N:ℝ)⁻¹ = Real.exp (-Real.log N) by rw [Real.exp_neg,Real.exp_log (by positivity)],←Real.exp_add,Real.exp_le_exp]
    linarith only [hr,mul_le_mul_of_nonneg_right (le_abs_self D) (show 0 ≤ r by linarith)]
  rw [cost]
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add,←mul_assoc,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ hz.ne',←mul_assoc,mul_div_cancel₀ _ hz.ne']
  linarith only [hh,he]

theorem weighted_moment (b : w.Frame) (hn : 0 < N) (hz : 0 < z)
    (h : ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤ Real.exp (D*rate P))
    (f : b.ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) :
    ∑ i, b.prob β i * (charge b i ^ 2*f i) ≤
      cost D z * rate P * (∑ i, b.prob β i * f i) + cost D z * step N ^ 2 := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (tail_line (D:=D) hn hz (charge b i ^ 2) (f i) (hf i) (hu i)
      (rate_bounds hn P).2 (rate_one hn P)) (b.prob_pos β i).le
  simp only [mul_add,Real.exp_sub,←mul_div_assoc,mul_left_comm (b.prob β _) (cost D z * rate P),
    mul_left_comm (b.prob β _) (step N ^ 2 / z),Finset.sum_add_distrib,←Finset.sum_div,
    ←Finset.mul_sum] at hh
  apply hh.trans
  apply add_le_add le_rfl
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ step N ^ 2 / z)).trans
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  unfold cost
  field_simp
  linarith only [mul_nonneg (abs_nonneg D) (sq_nonneg (step N))]

theorem second_moment (b : w.Frame) (hn : 0 < N) (hz : 0 < z)
    (h : ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤ Real.exp (D*rate P)) :
    moment b β 2 ≤ 2*cost D z * rate P := by
  have hh := weighted_moment b hn hz h (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [mul_one,b.prob_sum] at hh
  have ht : step N ^ 2 ≤ rate P :=
    (pow_le_one₀ (step_pos hn).le (step_le hn)).trans (rate_one hn P)
  unfold moment
  linarith only [hh,mul_le_mul_of_nonneg_left ht (by unfold cost; positivity : 0 ≤ cost D z)]

theorem fourth_moment (b : (system J Jz P).Frame) (hn : 0 < N) (hz : 0 < z)
    (h : ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤ Real.exp (D*rate P)) :
    moment b β 4 ≤ (2*cost D z^2+cost D z) * rate P^2 := by
  have hs (i : b.ι) : step N^2 * charge b i^2 ≤ 1 := by
    have ht := pow_le_pow_left₀ (mul_nonneg (step_pos hn).le (abs_nonneg _))
      (charge_size b hn i) 2
    rw [mul_pow,sq_abs] at ht
    linarith only [ht]
  have hh := weighted_moment b hn hz h (fun i => step N^2 * charge b i^2)
    (fun _ => by positivity) hs
  simp only [mul_left_comm (charge b _ ^ 2) (step N^2),
    show ∀ x : ℝ, x^2*x^2 = x^4 from fun x => by ring,
    mul_left_comm (b.prob β _) (step N^2),←Finset.mul_sum] at hh
  have ht := second_moment b hn hz h
  have h₁ := rate_one hn P
  have h₂ : 1 ≤ rate P^2 := one_le_pow₀ h₁
  have h₃ : 0 ≤ cost D z := by unfold cost; positivity
  have h₄ := mul_le_mul_of_nonneg_left ht (mul_nonneg h₃ (by linarith : 0 ≤ rate P))
  unfold moment at h₄ ⊢
  apply le_of_mul_le_mul_left _ (pow_pos (step_pos hn) 2)
  linarith only [hh,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (step N)),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg h₃ (sq_nonneg (step N)))]

end Squeezing.GraphEnergy.Gaussian
