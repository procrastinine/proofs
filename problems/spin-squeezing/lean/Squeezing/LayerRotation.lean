module

public import Squeezing.LayerEvolution
public import Squeezing.MixedNoiseAverage

@[expose] public section

/-!
# The random angle induced by the hidden register

Every hidden word is equally likely in the polarized product. The
resulting angle has an even distribution with first Fourier
coefficient $\cos(x)^M$. Its second coefficient is obtained by
replacing $x$ by $2x$.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed SpinBath FieldRotation
open scoped InnerProductSpace

variable {N M : ℕ}

theorem cosine_sum (M : ℕ) (x : ℝ) :
    (∑ y : Config M, Real.cos (x*bathCharge y)) = 2^M*Real.cos x^M := by
  induction M with
  | zero => simp [bathCharge,Config]
  | succ M ih =>
    rw [←(Fin.insertNthEquiv (fun _ : Fin (M+1) => Bool) (0 : Fin (M+1))).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib]
    calc
      _ = 2*Real.cos x*∑ y : Config M, Real.cos (x*bathCharge y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        change Real.cos (x*bathCharge ((0 : Fin (M+1)).insertNth (α:=fun _ => Bool) true y)) +
          Real.cos (x*bathCharge ((0 : Fin (M+1)).insertNth (α:=fun _ => Bool) false y)) = _
        rw [charge_insert,charge_insert]
        simp only [ite_true,Bool.false_eq_true,ite_false,mul_add,mul_one,mul_neg,
          Real.cos_add,Real.cos_neg,Real.sin_neg]
        ring
      _ = _ := by rw [ih,pow_succ,pow_succ]; ring

theorem cosine_average (M : ℕ) (x : ℝ) :
    average (law 0) (fun y : Config M => Real.cos (x*bathCharge y)) = Real.cos x^M := by
  simp only [average,law_fair,←Finset.mul_sum,cosine_sum]
  field_simp

theorem opposite (M : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    average (law 0) (fun y : Config M => f (-(x*bathCharge y))) =
    average (law 0) (fun y : Config M => f (x*bathCharge y)) := by
  simp only [average,law_fair]
  conv_rhs => rw [←Equiv.sum_comp (Parity.bitFlip M)]
  apply Finset.sum_congr rfl
  intro y _
  rw [show Parity.bitFlip M y = Parity.complement y from rfl,ChargeWave.spin_complement,
    mul_neg]

theorem pair_mean (M : ℕ) (x : ℝ) (ρ A : Op N) :
    2 * mean (phaseAverage M x ρ) A = average (law 0) (fun y : Config M =>
      mean (evolve (rot (x*bathCharge y)) ρ) A +
      mean (evolve (rot (-(x*bathCharge y))) ρ) A) := by
  rw [phaseAverage,Layer.mixture_mean,average_add,
    opposite M x (fun θ => mean (evolve (rot θ) ρ) A),two_mul]

theorem trig_average (M : ℕ) (x a b c : ℝ) :
    average (law 0) (fun y : Config M =>
      a + b*Real.cos (x*bathCharge y) + c*Real.cos (2*(x*bathCharge y))) =
      a + b*Real.cos x^M + c*Real.cos (2*x)^M := by
  simp_rw [←mul_assoc 2 x]
  rw [average_add,average_add,average_const (law_total _ _),average_scale,average_scale,
    cosine_average,cosine_average]

end Squeezing.Layer
