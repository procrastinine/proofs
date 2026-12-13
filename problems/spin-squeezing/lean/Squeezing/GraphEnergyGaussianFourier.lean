module

public import Squeezing.GraphEnergyGaussianStein

@[expose] public section

/-!
# Characteristic function and susceptibility at finite volume

The charge is divided by the square root of the volume. Its Fourier
transform is evaluated as the trace of the physical Gibbs state against
a charge rotation. The result is independent of the choice of eigenbasis.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {β m r K a T : ℝ} {w : Magnet N} {b : w.Frame}

def characteristic (H Q : Op N) (β t : ℝ) :=
  basisTrace (base H β * NormedSpace.exp ((((t*step N:ℝ):ℂ)*Complex.I) • Q))

def susceptibility (H Q : Op N) (β : ℝ) :=
  β * (gibbs H (Q^2) β - gibbs H Q β ^ 2) / N

theorem first (b : w.Frame) (β : ℝ) :
    moment b β 1 = step N * gibbs w.H w.Q β := by
  rw [moment,b.weighted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charge,pow_one,level_expval _ _ _ (b.B.norm_eq_one i) (b.hq i),mul_left_comm]

theorem second (b : w.Frame) (β : ℝ) :
    moment b β 2 = gibbs w.H (w.Q^2) β / N := by
  rw [moment,b.weighted,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : expval (w.Q^2) (b.B i) = b.charge i^2 := by
    apply level_expval _ _ _ (b.B.norm_eq_one i)
    rw [sq,mul_apply_eq_comp,b.hq,map_smul,b.hq,smul_smul,Complex.ofReal_pow,sq]
  rw [hh,charge,mul_pow,step_sq]
  ring

theorem susceptibility_eq (b : w.Frame) (β : ℝ) :
    susceptibility w.H w.Q β = β * (moment b β 2 - (moment b β 1)^2) := by
  rw [susceptibility,first,second,mul_pow,step_sq]
  ring

theorem base_level (b : w.Frame) (β : ℝ) (i : b.ι) :
    base w.H β (b.B i) = (b.prob β i:ℂ) • b.B i := by
  have he : Ward.gibbsRoot w.H β (b.B i) = (Real.sqrt (b.prob β i):ℂ) • b.B i :=
    Ward.root_level b.hE β i
  rw [base,mul_apply_eq_comp,he,map_smul,he,smul_smul,←sq,
    ←Complex.ofReal_pow,Real.sq_sqrt (b.prob_pos _ _).le]

theorem characteristic_eq (b : w.Frame) (β t : ℝ) :
    characteristic w.H w.Q β t =
      ∑ i, (b.prob β i:ℂ) * Complex.exp (((t*charge b i:ℝ):ℂ)*Complex.I) := by
  rw [characteristic,Ward.trace_basis _ b.B]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((((t*step N:ℝ):ℂ)*Complex.I) • w.Q) (b.B i) =
      (((t*charge b i:ℝ):ℂ)*Complex.I) • b.B i := by
    rw [smul_apply,b.hq,smul_smul,charge]
    push_cast
    module
  rw [mul_apply_eq_comp,exp_eigen _ _ _ he,map_smul,base_level,inner_smul_right,
    inner_smul_right,inner_self_eq_norm_sq_to_K,b.B.norm_eq_one]
  simp [mul_comm]

theorem characteristic_re (b : w.Frame) (β t : ℝ) :
    (characteristic w.H w.Q β t).re = ∑ i, b.prob β i * Real.cos (t*charge b i) := by
  rw [characteristic_eq b,Complex.re_sum]
  simp only [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem characteristic_im (b : w.Frame) (β t : ℝ) :
    (characteristic w.H w.Q β t).im = ∑ i, b.prob β i * Real.sin (t*charge b i) := by
  rw [characteristic_eq b,Complex.im_sum]
  simp only [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]

namespace Criteria

def budget (K T m a : ℝ) := steinCost K m T * (2*(a+1)/a) / m^2

theorem budget_nonneg (hK : 0 < K) (hT : 0 ≤ T) (ha : 0 < a) (m : ℝ) :
    0 ≤ budget K T m a := by
  have hp := price_pos hK hT
  unfold budget steinCost
  positivity

theorem wave (h : Criteria b β a m r K) (hβ : 0 < β) (hm : 0 < m) (ha : 0 < a)
    (he : step N*r ≤ 1) (hs : 2*price K 1*(step N*r) ≤ m^2*a)
    (v : Wave) (t : ℝ) :
    |(∑ i, b.prob β i * v.f (t*charge b i)) - Real.exp (-(t^2)/(2*a))*v.f 0| ≤
      |t/a| * budget K |t| m a * (step N*r) := by
  let g := b.data hβ ha (step_pos h.size)
  obtain ⟨y,hy,hh⟩ := v.increment g t
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  rw [←abs_of_nonneg (sq_nonneg m),←abs_mul,abs_of_nonneg (sq_nonneg m)]
  have ht := h.stein hβ he (abs_nonneg t) (v.smooth hy)
  apply ht.trans
  have hr := h.r_pos
  have hd := step_pos h.size
  have hp := price_pos h.K_pos (abs_nonneg t)
  have hk : 0 ≤ steinCost K m |t| * (step N*r) := by unfold steinCost; positivity
  apply (mul_le_mul_of_nonneg_left (h.absorb hβ hm ha he hs) hk).trans_eq
  unfold budget
  field_simp

theorem fourier (h : Criteria b β a m r K) (hβ : 0 < β) (hm : 0 < m) (ha : 0 < a)
    (he : step N*r ≤ 1) (hs : 2*price K 1*(step N*r) ≤ m^2*a) (t : ℝ) :
    ‖characteristic w.H w.Q β t - (Real.exp (-(t^2)/(2*a)):ℂ)‖ ≤
      2 * |t/a| * budget K |t| m a * (step N*r) := by
  have hx := h.wave hβ hm ha he hs Wave.cosine t
  have hy := h.wave hβ hm ha he hs Wave.sine t
  simp only [Wave.cosine,Wave.sine,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,sub_zero] at hx hy
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    characteristic_re b,characteristic_im b]
  linarith only [hx,hy]

end Criteria

end Squeezing.GraphEnergy.Gaussian
