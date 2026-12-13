module

public import Squeezing.MixedRotation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Averaging the axial phases of independent displacements

Only the characteristic function of one displacement coordinate at
the two spin-flip frequencies is needed. In particular a centered
Gaussian of variance $1/2$ multiplies the coherence by $e^{-g^2/4}$.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange ThermalQuench MeasureTheory ProbabilityTheory
open scoped NNReal

variable {r N : ℕ} {g p : ℝ} {ν : Measure ℝ}

abbrev rowLaw (N : ℕ) (ν : Measure ℝ) : Measure (Row N) :=
  Measure.pi (fun _ : Fin N => ν)

abbrev fieldLaw (r N : ℕ) (ν : Measure ℝ) : Measure (Field r N) :=
  Measure.pi (fun _ : Fin r => rowLaw N ν)

def damping (ν : Measure ℝ) (g p : ℝ) : Prop :=
  charFun ν g = (p:ℂ) ∧ charFun ν (-g) = (p:ℂ)

theorem damping.neg (h : damping ν g p) : damping ν (-g) p :=
  ⟨h.2,by rw [neg_neg,h.1]⟩

theorem gaussian_damping (g : ℝ) (v : ℝ≥0) :
    damping (gaussianReal 0 v) g (Real.exp (-(v:ℝ)*g^2/2)) := by
  constructor <;> rw [charFun_gaussianReal,Complex.ofReal_exp] <;>
    congr 1 <;> push_cast <;> ring

abbrev vacuum : Measure ℝ := gaussianReal 0 (1/2)

theorem vacuum_damping (g : ℝ) : damping vacuum g (Real.exp (-g^2/4)) := by
  have h := gaussian_damping g (1/2)
  rw [show (-((1/2:ℝ≥0):ℝ)*g^2/2) = -g^2/4 by push_cast; ring] at h
  exact h

def pairPhase (g : ℝ) (x y : Config N) (u : Row N) :=
  phase g u x * star (phase g u y)

theorem pairPhase_norm (g : ℝ) (x y : Config N) (u : Row N) :
    ‖pairPhase g x y u‖ = 1 := by
  rw [pairPhase,norm_mul,norm_star,phase_norm,phase_norm,mul_one]

@[fun_prop] theorem pairPhase_continuous (g : ℝ) (x y : Config N) :
    Continuous (pairPhase g x y) := by
  unfold pairPhase phase coupling
  fun_prop

theorem pairPhase_product (g : ℝ) (x y : Config N) (u : Row N) :
    pairPhase g x y u =
      ∏ i, Complex.exp (((g*(sgn (x i)-sgn (y i))/2:ℝ):ℂ)*(u i:ℂ)*Complex.I) := by
  rw [pairPhase,phase,phase,Complex.star_def,←Complex.exp_conj,
    map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,
    ←Complex.exp_add,←Complex.exp_sum]
  congr 1
  simp only [coupling,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

variable [IsProbabilityMeasure ν]

theorem damping.site (h : damping ν g p) (i j : Bool) :
    charFun ν (g*(sgn i-sgn j)/2) = multiplier p i j := by
  cases i <;> cases j
  · simp [sgn,multiplier]
  · rw [show g*(sgn false-sgn true)/2 = -g by norm_num [sgn]; ring,h.2]
    rfl
  · rw [show g*(sgn true-sgn false)/2 = g by norm_num [sgn],h.1]
    rfl
  · simp [sgn,multiplier]

theorem damping.row (h : damping ν g p) (x y : Config N) :
    ∫ u, pairPhase g x y u ∂rowLaw N ν =
      ∏ i, multiplier p (x i) (y i) := by
  simp_rw [pairPhase_product]
  rw [integral_fintype_prod_eq_prod (fun (i : Fin N) (s : ℝ) =>
    Complex.exp (((g*(sgn (x i)-sgn (y i))/2:ℝ):ℂ)*(s:ℂ)*Complex.I))]
  apply Finset.prod_congr rfl
  intro i _
  rw [←charFun_apply_real,h.site]

theorem damping.average (h : damping ν g p) (A : Op N) (x y : Config N) :
    ∫ u, element (evolve (rotation g u) A) x y ∂rowLaw N ν =
      element (dephase p A) x y := by
  simp_rw [rotation,evolve_diagonal]
  change (∫ u, pairPhase g x y u * element A x y ∂rowLaw N ν) = _
  rw [integral_mul_const,h.row,dephase_element]

end Squeezing.Mixed
