import Kpz.Profile.CoherentDerivative
import Kpz.Profile.CoherentSchur
import Kpz.Lax.CohAlg

/-!
# Coherent frame of a symmetric power

For a line with unit generator z the symmetric tensor action on its
projection is the pure state associated to the coherent vector zᵗ.
The invariant measure on lines therefore resolves the normalized trace.
No phase convention for the vector is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Lax
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d : ℕ} [NeZero d]

lemma unitVector_norm (z : Fin d → ℂ) :
    star z ⬝ᵥ z = ((nr z : ℝ) : ℂ) := by
  rw [nr_ofReal]
  rfl

lemma rotate_unitVector (u : unitaryGroup (Fin d) ℂ) (z : Fin d → ℂ) :
    nr (u.val *ᵥ z) = nr z := by
  apply Complex.ofReal_injective
  have hu : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  rw [← unitVector_norm, ← unitVector_norm, dot_mulVec_conj, mulVec_mulVec, hu, one_mulVec]

lemma rotate_Pz (u : unitaryGroup (Fin d) ℂ) (z : Fin d → ℂ) :
    rotate u.val (Pz z) = Pz (u.val *ᵥ z) := by
  rw [rotate, Pz, mul_vecMulVec, vecMulVec_mul, Pz, star_mulVec]

def line (z : Fin d → ℂ) (h : nr z = 1) : Plane (Fin d) :=
  ⟨Pz z, ⟨by
    change Pz z * Pz z = Pz z
    rw [Pz_mul_Pz, h, Complex.ofReal_one, one_smul], Pz_conjTranspose z⟩⟩

def firstLine (d : ℕ) [NeZero d] : Plane (Fin d) :=
  line (Pi.single 0 1) (by simp [nr, Pi.single_apply, apply_ite (fun a : ℂ => ‖a‖ ^ 2)])

lemma orbit_line (Q : Plane (Fin d)) (h : Q ∈ orbit (firstLine d)) :
    ∃ z : Fin d → ℂ, nr z = 1 ∧ Q.val = Pz z := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u.val *ᵥ (Pi.single 0 1), ?_, rotate_Pz u _⟩
  rw [rotate_unitVector]
  simp [nr, Pi.single_apply, apply_ite (fun a : ℂ => ‖a‖ ^ 2)]

variable (s : ℕ)

lemma symmetric_Pz (z : Fin d → ℂ) :
    (rhoA (Pz z) : Matrix (SymIdx d s) (SymIdx d s) ℂ) =
      vecMulVec (cohv z) (star (cohv z)) := by
  have ht : (tp (Pz z) : Matrix (Cfg d s) (Cfg d s) ℂ) = vecMulVec (zs z) (star (zs z)) := by
    ext x y
    simp only [tp, tpv, Pz, vecMulVec_apply, Pi.star_apply, zs, star_prod,
      Finset.prod_mul_distrib]
  rw [rhoA, ht, mul_vecMulVec, vecMulVec_mul, cohv, star_mulVec, conjTranspose_conjTranspose]

lemma symmetric_trace (Q : Plane (Fin d)) (h : Q ∈ orbit (firstLine d)) :
    trace (rhoA (s := s) Q.val) = 1 := by
  obtain ⟨z, hz, he⟩ := orbit_line Q h
  rw [he, symmetric_Pz, trace_vecMulVec, dotProduct_comm, star_cohv_cohv, hz,
    Complex.ofReal_one, one_pow]

lemma symmetric_symbol (Q : Plane (Fin d)) (h : Q ∈ orbit (firstLine d)) (x y : Fin d) :
    trace (rhoA (s := s) Q.val * symG y x) = (s : ℂ) * Q.val x y := by
  obtain ⟨z, hz, he⟩ := orbit_line Q h
  rw [he, symmetric_Pz, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
    ← dotProduct_mulVec, star_cohv_symG, hz, Complex.ofReal_one, one_pow, mul_one,
    Pz, vecMulVec_apply, Pi.star_apply, mul_comm (star (z y))]

lemma continuous_symmetric :
    Continuous fun Q : Plane (Fin d) => rhoA (s := s) Q.val := by
  have h : Continuous fun Q : Plane (Fin d) =>
      (tp Q.val : Matrix (Cfg d s) (Cfg d s) ℂ) := by
    refine continuous_matrix fun x y => ?_
    change Continuous fun Q : Plane (Fin d) => ∏ i, Q.val (x i) (y i)
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_apply (y i)).comp ((continuous_apply (x i)).comp continuous_subtype_val)
  exact (continuous_const.matrix_mul h).matrix_mul continuous_const

lemma symmetric_covariant (u : unitaryGroup (Fin d) ℂ) (Q : Plane (Fin d)) :
    rhoA (s := s) (rotatePlane u Q).val * rhoA u.val = rhoA u.val * rhoA Q.val := by
  have hu : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  change rhoA (s := s) (u.val * Q.val * u.valᴴ) * rhoA u.val = _
  rw [rhoA_mul, rhoA_mul, Matrix.mul_assoc (u.val * Q.val), hu, Matrix.mul_one]

/-- The invariant coherent frame for the existing symmetric-power basis. -/
def symmetricFrame (hd : 2 ≤ d) :
    Coherent (SymIdx d s) (Plane (Fin d)) (orbitLaw (firstLine d)) :=
  orbitFrame (firstLine d) (fun Q => rhoA Q.val) (continuous_symmetric s)
    (fun u => rhoA u.val) (fun u Q _ => symmetric_covariant s u Q)
    (fun _ h => rhoA_commutant hd h) (symmetric_trace s)
    (fun Q _ => by
      have hh : Q.valᴴ = Q.val := Q.property.isSelfAdjoint
      rw [rhoA_conjTranspose, hh])
    (fun Q _ => by
      have hp : Q.val * Q.val = Q.val := Q.property.isIdempotentElem
      rw [rhoA_mul, hp])

lemma symmetricFrame_proj (hd : 2 ≤ d) {Q : Plane (Fin d)}
    (h : Q ∈ orbit (firstLine d)) :
    (symmetricFrame s hd).proj Q = rhoA Q.val := by
  change rhoA (s := s) (retract (firstLine d) Q).val = _
  rw [retract_of_mem _ h]

end Kpz.Profile.Scatter
