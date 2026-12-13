module

public import Squeezing.ProductEnergyTrajectory
public import Squeezing.GraphEnergyMeanProduct
public import Squeezing.MixedGaussianPhase
public import Squeezing.ProductEnergyMesh

@[expose] public section

/-!
# The overlap between two polarized products

A rotation about the conserved charge changes only the phases of the
computational basis entries. Their product in the trace separates
over sites, giving an exact formula at any two angles.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Exchange Conjecture GuardHilbert HybridGibbs Mixed ThermalQuench
open scoped InnerProductSpace

variable {N : ℕ}

def turn (N : ℕ) (θ : ℝ) := rotation θ (fun _ : Fin N => 1)

def oriented (N : ℕ) (p θ : ℝ) := evolve (turn N θ) (state N p 0)

theorem turn_unitary (N : ℕ) (θ : ℝ) : turn N θ ∈ unitary (Op N) :=
  rotation_unitary _ _

theorem turn_eq (N : ℕ) (θ : ℝ) : turn N θ = propagator (jz N) (-θ) := by
  rw [turn,uniform_rotation,mul_one]

theorem trace_product (A B : Op N) :
    basisTrace (A*B) = ∑ x, ∑ y, element A x y * element B y x := by
  let b := EuclideanSpace.basisFun (Config N) ℂ
  have he (x : Config N) :
      element (A*B) x x = ∑ y, element A x y * element B y x := by
    unfold element
    rw [mul_apply_eq_comp,←ContinuousLinearMap.adjoint_inner_left,
      ←b.sum_inner_mul_inner]
    simp only [b,EuclideanSpace.basisFun_apply,ContinuousLinearMap.adjoint_inner_left]
  simp_rw [←he,element_apply]
  rfl

def oneEntry (p θ : ℝ) (x y : Bool) :=
  Complex.exp (((θ*(sgn x-sgn y)/2:ℝ):ℂ)*Complex.I) * (multiplier p x y/2)

theorem oriented_entry (p θ : ℝ) (x y : Config N) :
    element (oriented N p θ) x y = ∏ i, oneEntry p θ (x i) (y i) := by
  rw [oriented,turn,rotation,evolve_diagonal]
  change pairPhase θ x y (fun _ => 1) * _ = _
  rw [pairPhase_product,←dephase_initial,dephase_element,coherent_element]
  simp only [oneEntry,Complex.ofReal_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_one_div]

theorem site_overlap (p q θ φ : ℝ) :
    (∑ x, ∑ y, oneEntry p θ x y * oneEntry q φ y x) =
      (((1+p*q*Real.cos (θ-φ))/2:ℝ):ℂ) := by
  norm_num [oneEntry,sgn,multiplier,Complex.cos]
  simp only [←mul_assoc,mul_right_comm (Complex.exp _) (_:ℂ) (Complex.exp _)]
  ring_nf
  rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add]
  ring

theorem oriented_trace (N : ℕ) (p q θ φ : ℝ) :
    basisTrace (oriented N p θ * oriented N q φ) =
      (((1+p*q*Real.cos (θ-φ))/2:ℝ):ℂ)^N := by
  rw [trace_product]
  simp only [oriented_entry,←Finset.prod_mul_distrib]
  have hh (x : Config N) :
      (∑ y : Config N, ∏ i, oneEntry p θ (x i) (y i) * oneEntry q φ (y i) (x i)) =
      ∏ i, ∑ y, oneEntry p θ (x i) y * oneEntry q φ y (x i) := by
    rw [Fintype.prod_sum]
  simp_rw [hh]
  have hf := Fintype.prod_sum (fun (_ : Fin N) (x : Bool) =>
    ∑ y, oneEntry p θ x y * oneEntry q φ y x)
  rw [←hf,site_overlap,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem oriented_mean (N : ℕ) (p q θ φ : ℝ) :
    mean (oriented N p θ) (oriented N q φ) = ((1+p*q*Real.cos (θ-φ))/2)^N := by
  rw [mean,oriented_trace,←Complex.ofReal_pow,Complex.ofReal_re]

end Squeezing.ProductEnergy
