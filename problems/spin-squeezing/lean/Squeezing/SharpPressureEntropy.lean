module

public import Squeezing.SharpPressureResolvent

@[expose] public section

/-!
# Relative entropy under an orthonormal measurement

A diagonal measurement can only decrease relative entropy. With a
reference of the form exp H, this gives the variational form of the
Golden–Thompson inequality, including singular input densities.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy.Thermal HybridGibbs Mixed
open Ward GibbsSymmetry Finset NormedSpace
open scoped InnerProductSpace

variable {N : ℕ} {ρ H : Op N} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {b : OrthonormalBasis κ ℂ (Space N)} {q : κ → ℝ}

theorem exp_level (he : ∀ j, H (b j) = (q j:ℂ) • b j) (j : κ) :
    exp H (b j) = (Real.exp (q j):ℂ) • b j := by
  rw [Complex.ofReal_exp]
  exact exp_eigen _ _ _ (he j)

theorem exp_pos (hH : H.toLinearMap.IsSymmetric) {v : Space N} (hv : ‖v‖ = 1) :
    0 < expval (exp H) v := by
  obtain ⟨b,q,he⟩ := eigenbasis H hH
  rw [diagonal_form _ b (fun j => Real.exp (q j)) (exp_level he)]
  have hh : 0 < ∑ j, ‖⟪b j,v⟫_ℂ‖^2 := by
    rw [b.sum_sq_norm_inner_right,hv,one_pow]
    exact zero_lt_one
  obtain ⟨j,hu⟩ : ∃ j, 0 < ‖⟪b j,v⟫_ℂ‖^2 := by
    by_contra! hn
    exact hh.not_ge (sum_nonpos fun j _ => hn j)
  exact sum_pos' (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos (Real.exp_pos _) hu⟩

theorem mass_identity (d : Density ρ) (b : OrthonormalBasis κ ℂ (Space N)) :
    ∑ z : Fin (2^N) × κ, ‖⟪d.basis z.1,b z.2⟫_ℂ‖^2 * d.p z.1 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [←sum_mul,b.sum_sq_norm_inner_left,d.basis.norm_eq_one,one_pow,one_mul,d.sum_p]

theorem entropy_identity (d : Density ρ) (he : ∀ j, H (b j) = (q j:ℂ) • b j) :
    (∑ z : Fin (2^N) × κ, ‖⟪d.basis z.1,b z.2⟫_ℂ‖^2 *
      divTerm (d.p z.1) (Real.exp (q z.2))) = -d.entropy - mean ρ H := by
  rw [Fintype.sum_prod_type,Density.entropy,d.diagonal,←sum_neg_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_form _ b _ he]
  simp only [divTerm,Real.log_exp,Real.negMulLog,mul_sub,sum_sub_distrib,←sum_mul,
    b.sum_sq_norm_inner_left,d.basis.norm_eq_one,one_pow,one_mul,neg_mul,neg_neg]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [norm_inner_symm]
  ring

theorem measurement (d : Density ρ) (hH : H.toLinearMap.IsSymmetric)
    (c : OrthonormalBasis ι ℂ (Space N)) :
    ∑ i, divTerm (expval ρ (c i)) (expval (exp H) (c i)) ≤ -d.entropy - mean ρ H := by
  obtain ⟨b,q,he⟩ := eigenbasis H hH
  have hu (i) := exp_pos hH (c.norm_eq_one i)
  rw [←entropy_identity d he]
  apply div_le (w:=fun z : Fin (2^N) × Fin (2^N) => ‖⟪d.basis z.1,b z.2⟫_ℂ‖^2)
    (r:=fun z => d.p z.1) (s:=fun z => Real.exp (q z.2))
    (fun i => d.nonneg _) hu (fun j => d.p_nonneg j.1)
    (fun j => Real.exp_pos (q j.2)) ((d.trace_in c).trans (mass_identity d b).symm)
  exact fun _ ht => resolvent d c (exp_level he) (fun _ => Real.exp_pos _) hu ht

/-- A classical exponential estimate transfers to any quantum state,
with an entropy cost relative to the reference H. -/
theorem golden (d : Density ρ) (hH : H.toLinearMap.IsSymmetric)
    (c : OrthonormalBasis ι ℂ (Space N)) (v : ι → ℝ) {L : ℝ}
    (hz : (∑ i, expval (exp H) (c i)*Real.exp (v i)) ≤ Real.exp L) :
    d.entropy + mean ρ H + (∑ i, expval ρ (c i)*v i) ≤ L := by
  have hh := variational v (fun i => d.nonneg (c i)) (fun i => exp_pos hH (c.norm_eq_one i))
    (d.trace_in c) hz
  linarith only [hh,measurement d hH c]

end Squeezing.SharpPressure
