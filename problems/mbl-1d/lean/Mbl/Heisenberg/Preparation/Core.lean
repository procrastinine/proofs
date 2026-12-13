module

public import Mbl.Heisenberg.Preparation.Cut

/-!
# A controlled core and the local spectral estimate

After the clean cuts have been rotated, fix the values of their middle
spins. What remains is a family of ordinary finite Hermitian matrices.
Their perturbation depends weakly on the fields in the middles.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

/-- The logarithmic error exponent used for a core test. -/
def corePower (r : ℕ) : ℕ := 2^(12*r+50)

/-- The mesh is shared by all cores and choices of the controls. -/
structure Mesh (u : ℝ) (r : ℕ) where
  bin : ℝ → ℕ
  measurable : Measurable bin
  count : ∀ x : ℝ, (bin x : ℝ) < u^(200*corePower r)
  width : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → bin x = bin y → |x-y| ≤ (u^(100*corePower r))⁻¹

/-- A core on I with diagonal controls on M. The range J of the field
tests may extend beyond the two sets. The choice of the control spins
is fixed in this definition. -/
structure CoreProblem (u : ℝ) (I M J : Finset ℤ) where
  disjoint : Disjoint I M
  subset : I ∪ M ⊆ J
  active : Set Sample
  domain : Set Sample
  measurable : MeasurableSet[localSpace field J] active
  fields : ∀ ω ∈ active, ∀ z ∈ J, |ω z| ≤ 1
  margin : ∀ ω ∈ active, ∀ x : Sample, (∀ z ∈ J, |x z-ω z| ≤ (u^200)⁻¹) → x ∈ domain
  V : Sample → Op I
  V_meas : Measurable[localSpace field J] V
  V_congr : ∀ x ∈ domain, ∀ y ∈ domain, (∀ z ∈ I ∪ M, x z = y z) → V x = V y
  V_adjoint : ∀ x ∈ domain, IsSelfAdjoint (V x)
  V_conserve : ∀ x ∈ domain, Commute (V x) (totalUp I)
  V_along : ∀ x ∈ domain, ∀ v : Sample, (∀ z ∈ J, |v z| ≤ 1) →
    Along V domain x v (u^128)⁻¹ (u^900)⁻¹

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ}

def CoreProblem.matrix (P : CoreProblem u I M J) (ω : Sample) : Op I :=
  realDiag (energy I 1 ω) + P.V ω

def Mesh.same (m : Mesh u r) (J : Finset ℤ) (ω ω' : Sample) : Prop :=
  ∀ z ∈ J, m.bin (ω z) = m.bin (ω' z)

/-- A diagonalization of one core. Varying a control field changes the
energy very little. For two distinct labels there is at least one
field in the core which separates their energies. -/
structure CoreSolution (P : CoreProblem u I M J) (m : Mesh u r) where
  fault : Set Sample
  fault_meas : MeasurableSet[localSpace field J] fault
  fault_bound : LocalUpper field disorder J fault (u^(100*r))⁻¹
  E : Sample → Config I → ℝ
  U : Sample → Op I
  E_meas : ∀ s, Measurable[localSpace field J] (fun ω => E ω s)
  U_meas : Measurable[localSpace field J] U
  unit : ∀ ω, U ω ∈ unitary (Op I)
  conserve : ∀ ω, Commute (U ω) (totalUp I)
  diag : ∀ ω ∈ P.active, ω ∉ fault → coords (U ω) (P.matrix ω) = realDiag (E ω)
  E_bound : ∀ ω ∈ P.active, ω ∉ fault → ∀ ω' ∈ P.active, ω' ∉ fault → m.same J ω ω' →
    ∀ s, |E ω s - E ω' s| ≤ u^4 * ∑ z ∈ I, |ω z-ω' z| + (u^4)⁻¹ * ∑ z ∈ M, |ω z-ω' z|
  U_bound : ∀ ω ∈ P.active, ω ∉ fault → ∀ ω' ∈ P.active, ω' ∉ fault → m.same J ω ω' →
    ∀ h : ℝ, 0 ≤ h → (∀ z ∈ J, |ω z-ω' z| ≤ h) → ‖U ω-U ω'‖ ≤ u^(10*corePower r) * h
  pivot : ∀ s t : Config I, s ≠ t → ∃ p : Sample → ℤ, Measurable p ∧
    ∀ ω ∈ P.active, ω ∉ fault → p ω ∈ I ∧
      ∀ ω' ∈ P.active, ω' ∉ fault → m.same J ω ω' →
        (u^(2*corePower r))⁻¹ * |ω (p ω)-ω' (p ω)| ≤
          |(E ω s - E ω t) - (E ω' s - E ω' t)| +
          u^4 * ∑ z ∈ (I ∪ M).erase (p ω), |ω z-ω' z|

/-- The power required in the spectral estimate depends on the allowable
cluster size 2^r and is independent of the length of the core. -/
def CoreEstimate : Prop :=
  ∀ (u : ℝ) (r : ℕ), 2^20 ≤ u → 1 ≤ r → (corePower r : ℝ) ≤ u →
    ∀ (I M J : Finset ℤ), (2:ℝ)^J.card ≤ u → ∀ (P : CoreProblem u I M J)
      (m : Mesh u r), Nonempty (CoreSolution P m)

end Rotation

end Mbl.Heisenberg
