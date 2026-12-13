module

public import Squeezing.MixedNoiseThreshold
public import Squeezing.MixedSignsChannel

@[expose] public section

/-!
# The kinetic energy in a momentum fiber

The finite-spin operator at momentum $P$ contains the full square
$\alpha (P+gQ)^2$. Its evolution differs from the evolution at zero
momentum by a scalar phase and a common rotation through $2t\alpha gP$.
The factorization holds for any charge-conserving spin Hamiltonian.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed FieldRotation HybridQuench HybridGibbs
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N}

def fiber (K : Op N) (α g P : ℝ) :=
  K + (α:ℂ) • ((P:ℂ) • (1:Op N) + (g:ℂ) • jz N)^2

def drift (N : ℕ) (α g P : ℝ) :=
  ((α*P^2:ℝ):ℂ) • (1:Op N) + ((2*α*g*P:ℝ):ℂ) • jz N

def phaseFactor (α t P : ℝ) : ℂ :=
  Complex.exp (-((t*α*P^2:ℝ):ℂ) * Complex.I)

theorem phaseFactor_norm (α t P : ℝ) : ‖phaseFactor α t P‖ = 1 := by
  rw [phaseFactor,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

theorem split (K : Op N) (α g P : ℝ) :
    fiber K α g P = drift N α g P + (K + ((α*g^2:ℝ):ℂ) • (jz N)^2) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  let q := ∑ i,z x i
  change K v x + (α:ℂ) * ((P:ℂ) * ((P:ℂ)*v x + (g:ℂ)*(q*v x)) +
      (g:ℂ)*(q*((P:ℂ)*v x + (g:ℂ)*(q*v x)))) =
    (((α*P^2:ℝ):ℂ)*v x + ((2*α*g*P:ℝ):ℂ)*(q*v x)) +
      (K v x+((α*g^2:ℝ):ℂ)*(q*(q*v x)))
  push_cast
  ring

theorem drift_commutes (hz : Commute K (jz N)) (α g P : ℝ) :
    Commute (drift N α g P) (K + ((α*g^2:ℝ):ℂ) • (jz N)^2) := by
  apply Commute.add_left
  · exact commute_scalar (Commute.one_left _) _
  · apply commute_scalar
    exact hz.symm.add_right (commute_scalar ((Commute.refl _).pow_left 2) _).symm

theorem propagator_add {A B : Op N} (h : Commute A B) (t : ℝ) :
    propagator (A+B) t = propagator A t * propagator B t := by
  have he (c : ℂ) : c • (A+B) = c • A+c • B := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,add_apply,smul_add,add_apply,smul_apply,smul_apply]
  unfold propagator
  rw [he,exp_commuting (commute_scalar (commute_scalar h.symm _).symm _)]

theorem drift_evolution (N : ℕ) (α g P t : ℝ) :
    propagator (drift N α g P) t = diagonal
      (fun x => phaseFactor α t P * FieldRotation.phase (2*t*α*g*P) x) := by
  apply element_ext
  intro x y
  let q := ∑ i,z y i
  let u := EuclideanSpace.single y (1:ℂ)
  have hq : jz N u = q • u := diagonal_basis _ _
  have hA : ((-Complex.I*(t:ℂ)) • drift N α g P) u =
      (-((t*α*P^2:ℝ):ℂ)*Complex.I + (-((2*t*α*g*P:ℝ):ℂ)*Complex.I)*q) • u := by
    rw [drift,smul_apply,add_apply,smul_apply,smul_apply,hq,smul_smul,
      one_apply_eq_self,←add_smul,smul_smul]
    congr 1
    push_cast
    ring
  rw [element,element,propagator,exp_eigen _ _ _ hA,diagonal_basis,Complex.exp_add]
  rfl

theorem fiber_evolution (hz : Commute K (jz N)) (α g P t : ℝ) :
    propagator (fiber K α g P) t = diagonal
      (fun x => phaseFactor α t P * FieldRotation.phase (2*t*α*g*P) x) *
        propagator (K + ((α*g^2:ℝ):ℂ) • (jz N)^2) t := by
  rw [split,propagator_add (drift_commutes hz α g P),drift_evolution]

end Squeezing.MixedNoise
