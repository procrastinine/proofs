module

public import Squeezing.ProductEnergyOverlap

@[expose] public section

/-!
# Logarithms of a component and its mixture

Suppose the density ρ is bounded by M times another density η.
The relative eigenvalue ratio divided by M has expectation at most
one in the pair law. Testing this operator inequality on the inverse
of η applied to an eigenvector of ρ avoids operator monotonicity.
The other tail of the logarithm is controlled by the trace overlap
of the two square roots.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open Velocity GibbsSymmetry Ward
open scoped InnerProductSpace

variable {N : ℕ} {A B ρ η : Op N} {M : ℝ}

theorem two_tails (x : ℝ) :
    x^2 ≤ 2*Real.exp x + 8*Real.exp (-(x/2)) := by
  obtain h|h := le_total 0 x
  · have he := Real.pow_div_factorial_le_exp x h 2
    norm_num at he
    linarith only [he,Real.exp_pos (-(x/2))]
  have he := Real.pow_div_factorial_le_exp (-(x/2)) (by linarith only [h]) 2
  norm_num at he
  linarith only [he,Real.exp_pos x]

theorem strict_level {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Space N))
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (he : ∀ i, A (b i) = (p i:ℂ) • b i)
    {v : Space N} (hv : ‖v‖ = 1) : 0 < expval A v := by
  rw [diagonal_form _ b p he]
  have ht : ∑ j, ‖⟪b j,v⟫_ℂ‖^2 = 1 := by
    rw [b.sum_sq_norm_inner_right,hv,one_pow]
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (hp j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj))⟩

namespace Frame

variable (a : Frame ρ A) (b : Frame η B)

theorem inverse_test (hd : ∀ v, expval ρ v ≤ M*expval η v) (i : a.ι) :
    a.p i * ∑ j, 1/b.p j * ‖⟪b.basis j,a.basis i⟫_ℂ‖^2 ≤ M := by
  let S := spectral b.basis (fun j => 1/b.p j)
  let v := a.basis i
  let w := S v
  have hp : 0 < expval S v := strict_level b.basis (fun j => 1/b.p j)
    (fun j => one_div_pos.mpr (b.pos j)) (spectral_level _ _) (a.basis.norm_eq_one i)
  have he : η*S = 1 := by
    apply on_basis b.basis
    intro j
    unfold S
    rw [mul_apply_eq_comp,spectral_level,map_smul,b.eigen,smul_smul,
      ←Complex.ofReal_mul,one_div,inv_mul_cancel₀ (b.pos _).ne',Complex.ofReal_one,
      one_smul,one_apply_eq_self]
  have hr : expval η w = expval S v := by
    rw [expval,expval,show η w = v from congrArg (fun C : Op N => C v) he]
    exact congrArg Complex.re (spectral_move b.basis (fun j => 1/b.p j) v v).symm
  have ht : a.p i * expval S v ^ 2 ≤ expval ρ w := by
    rw [diagonal_form _ a.basis a.p a.eigen]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      a.p j*‖⟪a.basis j,w⟫_ℂ‖^2) (fun j _ => mul_nonneg (a.pos j).le
        (sq_nonneg _)) (Finset.mem_univ i))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le
      (Complex.re_le_norm _) _) (a.pos _).le
  have hu := ht.trans (hd w)
  rw [hr,sq,←mul_assoc] at hu
  rw [←diagonal_form S b.basis (fun j => 1/b.p j) (spectral_level _ _)]
  exact le_of_mul_le_mul_right hu hp

theorem exponential_ratio (hM : 0 < M) (hd : ∀ v, expval ρ v ≤ M*expval η v) :
    ∑ z, a.mass b z * Real.exp (a.logRatio b z - Real.log M) ≤ 1 := by
  apply le_trans _ a.sum.le
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left ((div_le_one hM).mpr
    (a.inverse_test b hd i)) (a.pos i).le
  rw [mul_one,Finset.mul_sum,Finset.sum_div,Finset.mul_sum] at hh
  apply le_trans _ hh
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mass,logRatio,Real.exp_sub,Real.exp_sub,Real.exp_log (a.pos i),
    Real.exp_log (b.pos j),Real.exp_log hM]
  exact le_of_eq (by ring)

theorem overlap : mean (half A) (half B) =
    ∑ z, a.mass b z * Real.exp (-(a.logRatio b z/2)) := by
  rw [mean,cyclic,trace_basis _ a.basis,Complex.re_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,half_level (a.log_eigen i),map_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  change Real.exp _ * expval (half B) (a.basis i) = _
  rw [diagonal_form _ b.basis (fun j => Real.exp (Real.log (b.p j)/2))
    (fun j => half_level (b.log_eigen j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass,logRatio,←mul_assoc,←Real.exp_add,mul_right_comm (a.p i)]
  conv_rhs => lhs; lhs; rw [←Real.exp_log (a.pos i)]
  rw [←Real.exp_add]
  congr 2
  ring

theorem overlap_ratio (hM : 0 < M) :
    ∑ z, a.mass b z * Real.exp (-((a.logRatio b z - Real.log M)/2)) =
      Real.sqrt M * mean (half A) (half B) := by
  rw [a.overlap b,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show -((a.logRatio b z - Real.log M)/2) = Real.log M/2 + -(a.logRatio b z/2) by ring,
    Real.exp_add,Real.exp_half,Real.exp_log hM]
  ring

theorem second_shift (c : ℝ) :
    rms ρ (A-B-(c:ℂ) • (1:Op N))^2 = ∑ z, a.mass b z * (a.logRatio b z-c)^2 := by
  rw [a.rms_eq,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←b.basis.sum_sq_norm_inner_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ⟪B (b.basis j),a.basis i⟫_ℂ = ⟪b.basis j,B (a.basis i)⟫_ℂ :=
    b.log_symmetric _ _
  rw [sub_apply,sub_apply,smul_apply,one_apply_eq_self,inner_sub_right,inner_sub_right,
    ←hs,a.log_eigen,b.log_eigen,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    inner_smul_right,←sub_mul,←sub_mul,←Complex.ofReal_sub,←Complex.ofReal_sub,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [mass,logRatio]
  ring

include a b in
theorem dominance (hM : 0 < M) (hd : ∀ v, expval ρ v ≤ M*expval η v) :
    rms ρ (A-B-(Real.log M:ℂ) • (1:Op N))^2 ≤
      2+8*(Real.sqrt M*mean (half A) (half B)) := by
  rw [a.second_shift b]
  apply le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (two_tails _) (a.mass_nonneg b z))
  simp only [mul_add,mul_left_comm (a.mass b _) (2:ℝ),mul_left_comm (a.mass b _) (8:ℝ),
    Finset.sum_add_distrib,←Finset.mul_sum,a.overlap_ratio b hM]
  exact add_le_add_left ((mul_le_mul_of_nonneg_left (a.exponential_ratio b hM hd)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)) _

end Frame
end Squeezing.ProductEnergy
