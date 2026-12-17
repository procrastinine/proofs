import Kpz.ThermalCurrent.VertexQuadraticPerturbed
import Kpz.ThermalCurrent.MarkedInterval
import Kpz.ThermalRegister.CurrentFourier
import Kpz.ThermalRegister.CurrentSuffixLimit

/-!
# Two observations on a complete marked portion

When the second cut lies past the portion the marked part acts as
a linear functional on the register output of the free suffix. For
earlier cuts inside the portion the marked part already contains
the entire second test.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}


variable (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (O : Insertion d)

/-- Product before tracing out the register. The first observable
is anchored at l and the second at a signed separation j. -/
def jointTest (l : ℕ) (j : ℤ) (n : ℕ) : Joint α d n :=
  (O.localOp R Q l n)ᴴ * prefixRegister R Q n ((l:ℤ)+1+j).toNat

/-- The complete marked portion with an arbitrary output at its right end. -/
def fullMatrix (b : Mark) : Mat α →L[ℂ] Mat α :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => contract (Mark.matrix η β b)
        ((O.localOp R Q (Mark.left b) (Mark.width b))ᴴ * registerSweep R X (Mark.width b))
      map_add' := by intro X Y; simp only [registerSweep,map_add,Matrix.add_mul,Matrix.mul_add]
      map_smul' := by
        intro z X
        simp only [registerSweep,map_smul,Matrix.smul_mul,Matrix.mul_smul,RingHom.id_apply] }

/-- The register matrix when the outgoing cut is still inside the mark. -/
def partialMatrix (b : Mark) (j : ℤ) : Mat α :=
  contract (Mark.matrix η β b) (jointTest R Q O (Mark.left b) j (Mark.width b))

def fullPair (b : Mark) : Mat α →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ntr (ρ * fullMatrix η β R Q O b X)
      map_add' := by intro X Y; rw [map_add,Matrix.mul_add,ntr_add]
      map_smul' := by intro z X; rw [map_smul,Matrix.mul_smul,ntr_smul,RingHom.id_apply,smul_eq_mul] }

def partialPair (b : Mark) (j : ℤ) : ℂ :=
  ntr (ρ * partialMatrix η β R Q O b j)

omit [Nonempty α] in
theorem fullPair_apply (b : Mark) (X : Mat α) :
    fullPair η β R Q ρ O b X = ntr (ρ * contract (Mark.matrix η β b)
        ((O.localOp R Q (Mark.left b) (Mark.width b))ᴴ * registerSweep R X (Mark.width b))) := rfl

def pairSeries (η : Bond d) (β : ℝ) (μ : Law) (R : Gate α d) (Q ρ : Mat α)
    (O : Insertion d) (j : ℤ) : ℂ :=
  ∑' b, (μ.mark b:ℂ) * (if j < -(Mark.left b:ℤ) then 0 else if j < Mark.endpoint b then
    partialPair η β R Q ρ O b j else
    fullPair η β R Q ρ O b (suffix η β R Q (j - Mark.endpoint b).toNat))

theorem jointTest_norm (j : ℤ) {l n : ℕ} (h : l+2 ≤ n) :
    ‖jointTest R Q O l j n‖ ≤ O.size Q * ‖Q‖ := by
  refine (norm_mul_le ..).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul (O.local_bound R Q h) (prefix_bound R Q _ _) (norm_nonneg _) (O.size_nonneg Q)

theorem fullMatrix_norm (b : Mark) (X : Mat α) :
    ‖fullMatrix η β R Q O b X‖ ≤ O.size Q * ‖X‖ := by
  change ‖contract _ (_ * _)‖ ≤ _
  refine (contract_norm (Mark.nonnegative η β b) (Mark.normalized η β b) _).trans
    ((norm_mul_le ..).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul (O.local_bound R Q (Mark.bounds b)) (norm_spin R X _) (norm_nonneg _)
    (O.size_nonneg Q)

theorem partialMatrix_norm (b : Mark) (j : ℤ) :
    ‖partialMatrix η β R Q O b j‖ ≤ O.size Q * ‖Q‖ :=
  (contract_norm (Mark.nonnegative η β b) (Mark.normalized η β b) _).trans
    (jointTest_norm R Q O j (Mark.bounds b))

theorem fullPair_norm (b : Mark) (X : Mat α) :
    ‖fullPair η β R Q ρ O b X‖ ≤ ‖ρ‖ * (O.size Q * ‖X‖) :=
  (trace_bound _).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (fullMatrix_norm η β R Q O b X) (norm_nonneg _)))

theorem partialPair_norm (b : Mark) (j : ℤ) :
    ‖partialPair η β R Q ρ O b j‖ ≤ ‖ρ‖ * (O.size Q * ‖Q‖) :=
  (trace_bound _).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (partialMatrix_norm η β R Q O b j) (norm_nonneg _)))

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
