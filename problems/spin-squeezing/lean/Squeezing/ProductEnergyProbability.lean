module

public import Squeezing.ProductEnergy

@[expose] public section

/-!
# An exact probability law for the logarithmic discrepancy

Sampling a level of the first density and measuring the other
eigenbasis gives a law on pairs of levels. Its log likelihood ratio
has first moment equal to the relative entropy and second moment
equal to the squared root mean square of the operator difference.
The two logarithms need not commute.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Frame

open ChainOperators Conjecture GuardHilbert Mixed MixedNoise Ward HybridGibbs
open scoped InnerProductSpace

variable {N : ℕ} {η ρ A B : Op N} (a : Frame η A) (b : Frame ρ B)

def mass (z : a.ι × b.ι) := a.p z.1 * ‖⟪b.basis z.2,a.basis z.1⟫_ℂ‖^2

def logRatio (z : a.ι × b.ι) := Real.log (a.p z.1)-Real.log (b.p z.2)

def tail (y : ℝ) := ∑ z, if y < a.logRatio b z then a.mass b z else 0

theorem mass_nonneg (z : a.ι × b.ι) : 0 ≤ a.mass b z :=
  mul_nonneg (a.pos _).le (sq_nonneg _)

theorem tail_nonneg (y : ℝ) : 0 ≤ a.tail b y := by
  refine Finset.sum_nonneg fun z _ => ?_
  split
  · exact a.mass_nonneg b _
  exact le_rfl

theorem mass_row (i : a.ι) : ∑ j, a.mass b (i,j) = a.p i := by
  simp only [mass,←Finset.mul_sum,b.basis.sum_sq_norm_inner_right,a.basis.norm_eq_one,
    one_pow,mul_one]

theorem total : ∑ z, a.mass b z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass_row,a.sum]

theorem log_swap (z : a.ι × b.ι) :
    Real.exp (-(a.logRatio b z)) * a.p z.1 = b.p z.2 := by
  rw [logRatio,neg_sub,Real.exp_sub,Real.exp_log (b.pos _),Real.exp_log (a.pos _),
    div_mul_cancel₀ _ (a.pos _).ne']

theorem change_measure : ∑ z, a.mass b z * Real.exp (-(a.logRatio b z)) = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Eq.trans _ b.sum
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [←b.mass_row a j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass,mass,mul_comm _ (Real.exp _),←mul_assoc,log_swap,norm_inner_symm]

theorem first : mean η (A-B) = ∑ z, a.mass b z * a.logRatio b z := by
  rw [mean_sub,a.diagonal,a.diagonal,←Finset.sum_sub_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [level_expval _ _ _ (a.basis.norm_eq_one i) (a.log_eigen i),
    diagonal_form _ b.basis (fun j => Real.log (b.p j)) b.log_eigen]
  simp only [logRatio,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,a.mass_row]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mass]
  ring

theorem second : D₂ η A B^2 = ∑ z, a.mass b z * (a.logRatio b z)^2 := by
  rw [D₂,a.rms_eq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←b.basis.sum_sq_norm_inner_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ⟪B (b.basis j),a.basis i⟫_ℂ = ⟪b.basis j,B (a.basis i)⟫_ℂ :=
    b.log_symmetric _ _
  rw [sub_apply,inner_sub_right,←hs,a.log_eigen,b.log_eigen,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right,←sub_mul,←Complex.ofReal_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [mass,logRatio]
  ring

include a b in
theorem entropy_nonneg : 0 ≤ mean η (A-B) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a.logRatio b z))) (a.mass_nonneg b z)
  simp only [mul_add,mul_neg,mul_one,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    a.total b,a.change_measure b] at he
  rw [a.first b]
  linarith only [he]

theorem tail_second {y : ℝ} (hy : 0 < y) : a.tail b y ≤ D₂ η A B^2/y^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hy),a.second b,tail,Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  split
  · next hh => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hh.le 2) (a.mass_nonneg b z)
  rw [zero_mul]
  exact mul_nonneg (a.mass_nonneg b z) (sq_nonneg _)

end Squeezing.ProductEnergy.Frame
