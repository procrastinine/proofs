module

public import Squeezing.ProductEnergy
public import Squeezing.MixedStationary
public import Squeezing.GraphEnergyMeanEntropy

@[expose] public section

/-!
# The finite-field product is the original mixed polarized state

A field h on the Pauli scale gives polarization tanh h. This computes
the exact logarithm of the density and its entropy, keeping the
normalization compatible with spin one half.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise SignedReadout SpinTraces OAT
open scoped InnerProductSpace

open Exchange HybridProduct ThermalTail
variable {N : ℕ}

theorem bias_exp (h : ℝ) (s : Bool) :
    bias (Real.tanh h) s = Real.exp (h*ThermalQuench.sgn s)/(2*Real.cosh h) := by
  have hp := Real.cosh_pos h
  cases s <;> simp only [bias,ThermalQuench.sgn,Bool.false_eq_true,ite_false,ite_true,
    Real.tanh_eq_sinh_div_cosh,mul_neg_one,mul_one,←Real.cosh_add_sinh,Real.cosh_neg,Real.sinh_neg]
  all_goals field_simp

theorem law_exp (h : ℝ) (b : Config N) :
    Mixed.law (Real.tanh h) b = Real.exp (2*h*level b) / (2*Real.cosh h)^N := by
  simp only [Mixed.law,bias_exp,Finset.prod_div_distrib,←Real.exp_sum,
    ←Finset.mul_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,level]
  rw [show 2*h*((∑ i, ThermalQuench.sgn (b i))/2) = h*∑ i, ThermalQuench.sgn (b i) by ring]

theorem law_positive (h : ℝ) (b : Config N) : 0 < Mixed.law (Real.tanh h) b := by
  rw [law_exp]
  have hh := Real.cosh_pos h
  positivity

theorem log_product (h : ℝ) (b : Config N) :
    Real.log (Mixed.law (Real.tanh h) b) = 2*h*level b - N*Real.log (2*Real.cosh h) := by
  have hh := Real.cosh_pos h
  rw [law_exp,Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_pow,Real.log_exp]

theorem product_eigen (h : ℝ) (b : Config N) :
    (((2*h:ℝ):ℂ) • jx N - ((N*Real.log (2*Real.cosh h):ℝ):ℂ) • (1:Op N)) (ket b) =
      (Real.log (Mixed.law (Real.tanh h) b):ℂ) • ket b := by
  rw [sub_apply,smul_apply,smul_apply,one_apply_eq_self,jx_eigen,smul_smul,←sub_smul,
    log_product,Complex.ofReal_sub,Complex.ofReal_mul (2*h) (level b)]
  rfl

def product_frame (N : ℕ) (h : ℝ) :
    ProductEnergy.Frame (state N (Real.tanh h) 0)
      (((2*h:ℝ):ℂ) • jx N - ((N*Real.log (2*Real.cosh h):ℝ):ℂ) • (1 : Op N)) :=
  Classical.choice (by
    obtain ⟨b,hb⟩ := ket_basis N
    exact ⟨⟨_,inferInstance,b,Mixed.law (Real.tanh h),law_positive h,law_total _ _,
      fun i => by rw [hb,state_ket],fun i => by rw [hb,product_eigen]⟩⟩)

theorem product_exp (N : ℕ) (h : ℝ) :
    state N (Real.tanh h) 0 =
      ((2*Real.cosh h)^N : ℂ)⁻¹ • NormedSpace.exp (((2*h:ℝ):ℂ) • jx N) := by
  obtain ⟨b,hb⟩ := ket_basis N
  apply Velocity.on_basis b
  intro i
  have he : (((2*h:ℝ):ℂ) • jx N) (ket i) = ((2*h*level i:ℝ):ℂ) • ket i := by
    rw [smul_apply,jx_eigen,smul_smul,Complex.ofReal_mul (2*h) (level i)]
    rfl
  rw [hb,state_ket,smul_apply,exp_eigen _ _ _ he,←Complex.ofReal_exp,smul_smul,
    law_exp,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,
    div_eq_mul_inv,mul_comm]

theorem product_meanX (N : ℕ) (p : ℝ) : mean (state N p 0) (jx N) = N*p/2 := by
  have hx (b : Config N) : expval (jx N) (twisted b 0) = level b := by
    rw [twisted_initial]
    exact level_expval _ _ _ (ket_norm b) (jx_eigen b)
  rw [state,mixture_mean]
  simp only [average,hx,level,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (i : Fin N) : ∑ b : Config N, Mixed.law p b * ThermalQuench.sgn (b i) = p :=
    law_sign p i
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem product_entropy (N : ℕ) (h : ℝ) :
    (product_frame N h).density.entropy =
      N*(Real.log (2*Real.cosh h)-h*Real.tanh h) := by
  let F := product_frame N h
  let A := ((2*h:ℝ):ℂ) • jx N - ((N*Real.log (2*Real.cosh h):ℝ):ℂ) • (1:Op N)
  have hs : F.density.entropy = -mean (state N (Real.tanh h) 0) A := by
    rw [F.density.entropy_in F.eigen,F.diagonal,←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [level_expval A _ _ (F.basis.norm_eq_one _) (F.log_eigen i),Real.negMulLog]
    ring
  rw [hs]
  unfold A
  rw [mean_sub,mean_scale,mean_scale,mean_one F.trace,product_meanX]
  ring

end Squeezing.GraphEnergy.MeanField
