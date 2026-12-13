module

public import Squeezing.DiagonalPressureGibbs
public import Squeezing.GraphEnergyMeanMeasurement

@[expose] public section

/-!
# A pressure bound for a noncommuting exponential weight
-/

noncomputable section
namespace Squeezing.DiagonalPressure
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity GibbsSymmetry Ward
open scoped InnerProductSpace
variable {N : ℕ} {ρ σ A B D : Op N} {p q x s : ℝ}

open Velocity.Pointer QuarticThermal.Distance NormedSpace
variable {C E T : Op N} {k : ℝ}

/-- The Hermitian part of the similarity transform of A, plus the applied field. -/
def deformed (A C : Op N) :=
  C + ((1/2:ℝ):ℂ) • (expo C ((1/2:ℝ):ℂ)*A*expo C ((-1/2:ℝ):ℂ) +
    expo C ((-1/2:ℝ):ℂ)*A*expo C ((1/2:ℝ):ℂ))

theorem deformed_symm (ha : A.toLinearMap.IsSymmetric) (hc : C.toLinearMap.IsSymmetric) :
    (deformed A C).toLinearMap.IsSymmetric := by
  apply LinearMap.IsSymmetric.add hc
  apply scalar_symmetric _ (1/2)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  have he (x : ℝ) : star (expo C (x:ℂ)) = expo C (x:ℂ) :=
    IsSelfAdjoint.exp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (scalar_symmetric hc x))
  have hh : star A = A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  unfold IsSelfAdjoint
  rw [star_add,star_mul,star_mul,star_mul,star_mul,he,he,hh,←mul_assoc,←mul_assoc,add_comm]

theorem congruence (A C : Op N) :
    let D := expo C ((1/2:ℝ):ℂ)
    D*deformed A C*D = D^2*C + ((1/2:ℝ):ℂ) • (D^2*A+A*D^2) := by
  let D := expo C ((1/2:ℝ):ℂ)
  let E := expo C ((-1/2:ℝ):ℂ)
  have h : D*E = 1 := by
    unfold D E
    rw [←expo_add,←Complex.ofReal_add,show (1/2:ℝ)+(-1/2)=0 by ring,Complex.ofReal_zero,expo_zero]
  have g : E*D = 1 := by
    unfold D E
    rw [←expo_add,←Complex.ofReal_add,show (-1/2:ℝ)+(1/2)=0 by ring,Complex.ofReal_zero,expo_zero]
  have hc : Commute C D := (HybridQuench.commute_scalar (Commute.refl C) _).exp_left.symm
  change D*(C+((1/2:ℝ):ℂ) • (D*A*E+E*A*D))*D = D^2*C + ((1/2:ℝ):ℂ) • (D^2*A+A*D^2)
  rw [mul_add,mul_scalar,add_mul,scalar_mul,mul_assoc D C,hc.eq,←mul_assoc D D,
    mul_add,add_mul,←mul_assoc D (E*A),←mul_assoc D E,h,one_mul,sq]
  simp only [mul_assoc,g,mul_one]

/-- Product of two positive exponentials, with no assumption that the
two generators commute. -/
theorem reverse (ha : A.toLinearMap.IsSymmetric) (hc : C.toLinearMap.IsSymmetric) :
    mean (exp A) (exp C) ≤ (basisTrace (exp (deformed A C))).re := by
  let B := deformed A C
  have hb : B.toLinearMap.IsSymmetric := deformed_symm ha hc
  let D := expo C ((1/2:ℝ):ℂ)
  have h : mean (exp A) (exp C) ≤ Real.exp (logZ B (-1)+0) := by
    apply claim (D:=D) ha hb hc rfl
    have hh : D*B*D = D^2*C + ((1/2:ℝ):ℂ) • (D^2*A+A*D^2) := congruence A C
    rw [hh,mean_add,mean_scale,mean_add,circle ha]
    linarith
  obtain ⟨b,E,he⟩ := eigenbasis _ hb
  have hz := gibbs_partition he (-1)
  rw [unit] at hz
  let : NeZero (2^N) := ⟨by positivity⟩
  change mean (exp A) (exp C) ≤ (basisTrace (exp B)).re
  rwa [logZ_eq he,add_zero,Real.exp_log (partition_pos _ _),←Complex.ofReal_re
    (partition E (-1)),←hz] at h

end Squeezing.DiagonalPressure
