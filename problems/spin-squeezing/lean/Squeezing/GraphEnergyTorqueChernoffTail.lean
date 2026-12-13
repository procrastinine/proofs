module

public import Squeezing.GraphEnergyTorqueChernoffBound
public import Squeezing.VelocityTail

@[expose] public section

/-!
# Two-sided tails when the pressure bound has an additive error

A finite free-energy penalty survives once in the logarithmic tail bound.
It is paid independently of the choice of conjugate field.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}
variable {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ} {t : ℝ}


/-- Chernoff's bound for the spectral measurement of a possibly noncommuting source. -/
theorem measured_tail (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i) (hx : 0 ≤ x) (t : ℝ) :
    gibbs H (tail b d t) β ≤ Real.exp (-x*t)*(mgf H D β x+mgf H D β (-x)) := by
  obtain ⟨a,E,he⟩ := eigenbasis H h
  rw [mgf,mgf,Complex.ofReal_neg,gibbs_basis he,gibbs_basis he,gibbs_basis he,
    ←sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hf := envelope_form hd (f:=fun i => if t ≤ |d i| then 1 else 0)
    (fun i => projection_le hx t) (a j)
  unfold tail
  linarith only [mul_le_mul_of_nonneg_left hf (law_pos E β j).le]

theorem shifted_tail (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (c+K*x^2)) (hk : 0 < K) (ht : 0 ≤ t) :
    gibbs H (tail b d t) β ≤ 2*Real.exp (c-t^2/(4*K)) := by
  let x := t/(2*K)
  have hx : 0 ≤ x := by unfold x; positivity
  refine (measured_tail h hd hx t).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hg x) (hg (-x))) (Real.exp_pos _).le).trans_eq ?_
  rw [neg_sq,←two_mul,mul_left_comm,←Real.exp_add]
  congr 2
  unfold x
  field_simp
  ring

theorem source_tail (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (w : Nested D H R L) (hr : 0 < R) (hl : 0 ≤ L) (hj : L ≤ J)
    (hm : 0 ≤ M) (hn : ‖D‖ ≤ M*R) (hc : 0 ≤ c)
    (hp : ∀ x : ℝ, J*|x| ≤ R → Capped ((-β:ℂ) • H + (x:ℂ) • D)
      (logZ H β+(c+K*x^2))) (he : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hs : 0 < sourceCost β L M J K) (ht : 0 ≤ t) :
    gibbs H (tail b d t) β ≤ 2*Real.exp (c-t^2/(4*sourceCost β L M J K)) :=
  shifted_tail h he (source_bound h hd w hr hl hj hm hn hc hp) hs ht


end Squeezing.GraphEnergy.TorqueChernoff
