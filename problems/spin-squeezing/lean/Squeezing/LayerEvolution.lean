module

public import Squeezing.LayerProduct
public import Squeezing.MixedNoiseDressed
public import Squeezing.Rotational

@[expose] public section

/-!
# Reduced evolution under the two microscopic Hamiltonians

On each hidden word a scalar phase drops out. The coupled Hamiltonian
also produces a common rotation by the hidden charge times twice
the twisting angle. In the decoupled Hamiltonian no rotation remains.
The exchange may be any rotationally invariant interaction on the
measured spins.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed Axial FieldRotation SpinBath
open scoped InnerProductSpace

variable {N M : ℕ} {K : Op N}

theorem dephase_identity (A : Op N) : dephase 1 A = A := by
  apply element_ext
  intro x y
  have h (i j : Bool) : multiplier 1 i j = 1 := by simp [multiplier]
  simp only [dephase_element,h,Finset.prod_const_one,one_mul]

theorem rotated_identity (A : Op N) : evolve (rot 0) A = A := by
  apply element_ext
  intro x y
  simp [rot,evolve_diagonal,FieldRotation.phase]

theorem linear_phase (N : ℕ) (h e t : ℝ) :
    propagator (profile N (fun m => h*m + e)) t = diagonal
      (fun x => MixedNoise.phaseFactor e t 1 * FieldRotation.phase (t*h) x) := by
  apply element_ext
  intro x y
  let u := EuclideanSpace.single y (1:ℂ)
  have he : ((-Complex.I*(t:ℂ)) • profile N (fun m => h*m+e)) u =
      (-((t*e*1^2:ℝ):ℂ)*Complex.I +
       (-((t*h:ℝ):ℂ)*Complex.I)*(∑ i,z y i)) • u := by
    rw [smul_apply,profile,diagonal_basis,smul_smul,ChainPhase.z_sum]
    congr 1
    push_cast
    ring
  rw [element,element,propagator,HybridGibbs.exp_eigen _ _ _ he,diagonal_basis,Complex.exp_add]
  rfl

theorem sector_evolution (hK : Rotational K) (χ h e t : ℝ) :
    propagator (sector K χ h e) t = diagonal
      (fun x => MixedNoise.phaseFactor e t 1 * FieldRotation.phase (t*h) x) *
        propagator (K + (χ:ℂ) • (jz N)^2) t := by
  have he : sector K χ h e =
      profile N (fun m => h*m+e) + (K + (χ:ℂ) • (jz N)^2) := by
    rw [sector,show (fun m : ℝ => χ*m^2+h*m+e) =
      (fun m => χ*m^2+(h*m+e)) by funext; ring,profile_add,profile_quadratic]
    abel
  have hz : Commute (K + (χ:ℂ) • (jz N)^2) (jz N) :=
    hK.z.add_left (HybridQuench.commute_scalar ((Commute.refl _).pow_left 2) _)
  rw [he,MixedNoise.propagator_add (Rotational.commute_profile hz _).symm,linear_phase]

theorem sector_state (hK : Rotational K) (χ h e t : ℝ) :
    evolve (propagator (sector K χ h e) t) (projector (plusX N)) =
      evolve (rot (t*h)) (state N 1 (t*χ)) := by
  have ht := combined_exchange hK.symmetric hK.x hK.z t χ 1 1
  rw [dephase_identity,dephase_identity,one_mul] at ht
  rw [sector_evolution hK,evolve_product,
    MixedNoise.scalar_rotation (MixedNoise.phaseFactor_norm _ _ _),ht]

/-- The hidden product induces one random angle shared by all measured sites. -/
def phaseAverage (M : ℕ) (x : ℝ) (ρ : Op N) :=
  Layer.mixture (fun y : Config M => evolve (rot (x*bathCharge y)) ρ)

theorem good_reduced (hK : Rotational K) (a b : ℝ) (V : Config M → ℝ) (t : ℝ) :
    reduced M (good K M a b + hidden V) t = state N 1 (t*(a/(2*N))) := by
  rw [good_eq,reduced_block]
  simp only [goodBlock,sector_state hK,mul_zero,rotated_identity,mixture_const]

theorem bad_reduced (hK : Rotational K) (b : ℝ) (V : Config M → ℝ) (t : ℝ) :
    reduced M (bad K M b + hidden V) t =
      phaseAverage M (t*(b/N)) (state N 1 (t*(b/N))) := by
  rw [bad_eq,reduced_block]
  simp only [badBlock,sector_state hK,phaseAverage,mul_assoc]

end Squeezing.Layer
