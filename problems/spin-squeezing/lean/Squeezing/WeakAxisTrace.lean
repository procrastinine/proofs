module

public import Squeezing.WeakAxisTraceSum

@[expose] public section

/-!
# The trace on the two-reversal sector

The state is unrestricted. Resolving the polarized source in the
product basis puts the entire input on nearest-neighbor pairs.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


namespace Trace

theorem near (hb : 0 < b) (hN : b < N) (v : Space N) :
    ∑ i, ‖amplitude v i (i+1)‖^2 ≤
      8 * (‖v‖^2/(b:ℝ)+(b:ℝ)*expval (kinetic N) v) := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    first (value v i) (jump v i) (jump_eq hN v i)
  have hz (i : Fin N) : value v i 0 = amplitude v i (i+1) := rfl
  simp only [hz,←mul_sum,sum_add_distrib] at hh
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hx := mul_le_mul_of_nonneg_left (jumps_bound hN v) (sq_nonneg (b:ℝ))
  apply (mul_le_mul_iff_right₀ hb').mp
  rw [←mul_assoc,mul_comm (b:ℝ) 8,mul_assoc,mul_add,mul_div_cancel₀ _ hb'.ne']
  linarith only [hh,values_bound hN v,hx,sq_nonneg ‖v‖]

theorem near_sum (v : Space N) :
    ‖∑ i, amplitude v i (i+1)‖^2 ≤ (N:ℝ) * ∑ i, ‖amplitude v i (i+1)‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ))
    (fun i => ‖amplitude v i (i+1)‖)

end Trace

theorem source_trace (hb : 0 < b) (hN : b < N) (g : ℝ) (v : Space N) :
    ‖⟪v,generator N g (plusX N)⟫_ℂ‖^2 ≤
      g^2*N*(‖v‖^2/(b:ℝ)+(b:ℝ)*expval (kinetic N) v) := by
  rw [←inner_conj_symm,Complex.norm_conj,Trace.source,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,norm_div,norm_one,Complex.norm_ofNat,
    mul_pow,mul_pow,sq_abs]
  have he := (Trace.near_sum v).trans (mul_le_mul_of_nonneg_left
    (Trace.near hb hN v) (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_left he (sq_nonneg g)
  linarith only [ht,mul_nonneg (sq_nonneg g)
    (sq_nonneg ‖∑ i, Trace.amplitude v i (i+1)‖)]

end Squeezing.WeakAxis
