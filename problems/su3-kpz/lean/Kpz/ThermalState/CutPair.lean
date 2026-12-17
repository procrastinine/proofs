import Kpz.ThermalState.CutFunctional

/-!
# The cut commutator as an ordinary static correlation

A rotation of both halves of the chain leaves the Gibbs state fixed.
Moving the two rotations through the Gibbs expectation therefore
reduces the crossing commutator to the adjoint Casimir times the static
product of the partial spins. This works separately in each direction.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

section Algebra

variable (b : ℤ) (β : ℝ) (k : Fin n) (p q r : One d)

lemma rotation_open (hp : η.Conserves p) :
    rotationZero (insertedMean (η.HZ b n) 1 β) p :=
  insertedMean_rotation p _ _ β (η.HZ_comm_total hp b n) (Commute.one_left _)

/-- Invariance of a product of partial spins under a common rotation. -/
theorem cut_ward (hp : η.Conserves p) :
    gibbs (η.HZ b n) β (left k (adM p q) * right k r) =
      -gibbs (η.HZ b n) β (left k q * right k (adM p r)) := by
  simpa only [insertedMean,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using
    rotationZero.cross _ k p q r (rotation_open b β p hp)

theorem cut_double_ward (hp : η.Conserves p) (hq : η.Conserves q) :
    gibbs (η.HZ b n) β (left k (adM q (adM p q)) * right k p) =
      -gibbs (η.HZ b n) β (left k q * right k (adM p (adM p q))) := by
  simpa only [insertedMean,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using
    rotationZero.twice _ k p q (rotation_open b β p hp) (rotation_open b β q hq)

/-- The crossing correlation identity before the thermodynamic limit. -/
theorem crossing_static (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) :
    gibbs (η.HZ b n) β (spinDeriv (left k (V.act v)) (ordered V (V.act v) n)) =
      -(G.Cadj:ℂ) * gibbs (η.HZ b n) β (left k (V.act v) * right k (V.act v)) := by
  simpa only [insertedMean,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using
    crossing_functional _ k v
      (fun a => rotation_open b β (V.T a) (invariant_conserves_basis he hi a))
      (rotation_open b β (V.act v) (invariant_conserves he hi v))

end Algebra

end Kpz.ThermalState
