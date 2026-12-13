module

public import Squeezing.GraphEnergyRadialJoint
public import Squeezing.GraphEnergyRadialCoupling

@[expose] public section

/-!
# Characteristic functions of the measured spin length and axial charge
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Gaussian (level)

theorem weighted_abs_sq (p a : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    (∑ i, p i * |a i|)^2 ≤ ∑ i, p i * (a i)^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * |a i|)
  simpa only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (hp _),h,one_mul,sq_abs] using hh

theorem coupled_abs (f : (system J Jz P).Frame) (h : Regular P 0) (hg : Gap P c)
    (hn : 0 < N) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) :
    ∑ i, ∑ l : Fin (N+1), weight f β i l * |level N l.val m - energy f β J m i| ≤
      |diffCost J Jz β c / J * (step N * rate P)| := by
  have hh := weighted_abs_sq (fun p : f.ι × Fin (N+1) => weight f β p.1 p.2)
    (fun p => level N p.2.val m - energy f β J m p.1) (fun _ => weight_nn _ _ _ _)
    (by rw [Fintype.sum_prod_type,weight_total])
  simp only [Fintype.sum_prod_type] at hh
  exact (le_abs_self _).trans (sq_le_sq.mp (hh.trans (coupled_sq f h hg hn hc hz hj hβ hm)))

def spinLaw (f : (system J Jz P).Frame) (β m : ℝ) : ProbabilityMeasure PairSpace :=
  empirical (fun p : f.ι × Fin (N+1) => weight f β p.1 p.2) (fun _ => weight_nn _ _ _ _)
    (by rw [Fintype.sum_prod_type,weight_total])
    (fun p => WithLp.toLp 2 (level N p.2.val m,charge f p.1))

def spinChar (f : (system J Jz P).Frame) (β m t s : ℝ) :=
  ∑ i, ∑ l : Fin (N+1), (weight f β i l:ℂ) *
    Complex.exp (((t*level N l.val m + s*charge f i:ℝ):ℂ)*Complex.I)

theorem spinLaw_char (f : (system J Jz P).Frame) (β m : ℝ) (z : PairSpace) :
    charFun (spinLaw f β m : Measure PairSpace) z =
      spinChar f β m (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
  rw [charFun_apply,spinLaw,empirical_integral,spinChar,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [WithLp.prod_inner_apply]
  simp

theorem exponential_dist (a b t y : ℝ) :
    ‖Complex.exp (((t*a+y:ℝ):ℂ)*Complex.I) - Complex.exp (((t*b+y:ℝ):ℂ)*Complex.I)‖ ≤
      2*|t| * |a-b| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  refine (add_le_add (Real.abs_cos_sub_cos_le _ _) (Real.abs_sin_sub_sin_le _ _)).trans_eq ?_
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul]
  ring

theorem spinChar_bound (f : (system J Jz P).Frame) (h : Regular P 0) (hg : Gap P c)
    (hn : 0 < N) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (t s : ℝ) :
    ‖spinChar f β m t s - jointChar f β J m t s‖ ≤
      2*|t| * |diffCost J Jz β c / J * (step N * rate P)| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coupled_abs f h hg hn hc hz hj hβ hm)
    (by positivity : 0 ≤ 2*|t|))
  rw [spinChar,jointChar,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [←weight_row f β i,Complex.ofReal_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left (exponential_dist _ _ _ _) (weight_nn _ _ _ _)).trans_eq
    (by ring)


end Squeezing.GraphEnergy.Radial
