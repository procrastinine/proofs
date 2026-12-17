import Kpz.ThermalDefect.PathFamily
import Kpz.ThermalDefect.TraceNormalization

/-!
# From elementary matrix units to the spin and highest vector

An inclusion that respects the matrix units automatically carries
the full unitary spin action with the correct trace normalization.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

variable {D : RectangleModule (Fin d) k b m} {S : Kpz.LaxFamily.Setting n k}

def Placement.Units (P : Placement k d b m) (D : RectangleModule (Fin d) k b m) :=
  ∀ i j, Gfull k (b*m) i j * P.j = P.j * D.X j i

lemma Placement.Units.on_vector (h : P.Units D) (i j : Fin k) (v : Fin d → ℂ) :
    Gfull k (b*m) i j *ᵥ P.j *ᵥ v = P.j *ᵥ D.X j i *ᵥ v := by
  rw [mulVec_mulVec,h i j,mulVec_mulVec]

lemma Placement.Units.top (h : P.Units D) : P.Top D.ξ := by
  refine ⟨fun hz => ?_,⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · have e := D.unit
    rw [hz,dotProduct_zero] at e
    exact zero_ne_one e
  · rw [h.on_vector,D.toPrimitive.highest.diag,mulVec_smul]
  · rw [h.on_vector,D.toPrimitive.highest.kill i j hij,mulVec_zero]

lemma Placement.Units.action (h : P.Units D) (q : Matrix (Fin k) (Fin k) ℂ) :
    (∑ p : Fin (b*m), loc p q) * P.j = P.j * D.action q := by
  have e : (∑ p : Fin (b*m), loc p q) = ∑ i, ∑ j, q i j • Gfull k (b*m) i j := by
    conv_lhs => rw [matrix_eq_sum_eu q]
    simp only [loc_sum,loc_smul,Gfull,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [e]
  change _ = P.j * contract q D.X
  simp only [contract,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]

theorem Placement.Units.carries [NeZero k] [NeZero d] (h : P.Units D)
    (hS : IsDefiningSU S) (hb : b ≤ k) :
    P.Carries (unitScale S.V) (unitScale (D.aux S hS hb)) := by
  intro x
  change (∑ p : Fin (b*m), loc p ((↑(Real.sqrt 2):ℂ) • S.V.T x)) * P.j =
    P.j * ((↑(Real.sqrt 2):ℂ) • D.action (S.V.T x))
  rw [h.action,map_smul]

end Kpz.ThermalDefect.Slots
