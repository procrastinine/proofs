import Kpz.ThermalRegister.CurrentReflection
import Kpz.ThermalRegister.CurrentDirection

/-!
# The full marked current and its part with two differences

A single difference changes the physical output by a translate of
one fixed matrix. After averaging the marked current, reflection
removes their sum. The empty sweep gives a scalar and contributes
zero on each individual marked block.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

variable (R : Gate α d) (Z H : Mat α)

def localMatrix : One d :=
  ∑ p : Index d, ntr (weight R p H * Z) •
    (eu p.1.1 p.1.2 * eu p.2.1 p.2.2)

omit [NeZero d] in
lemma single_identity (i : Fin n) :
    vertexMoment (vertexDelta R i (auxHom α (Cfg d n) Z)) H = loc i (localMatrix R Z H) := by
  have hm : Fresh i (auxHom α (Cfg d n) Z) := fun _ => aux_site_comm _ _
  have he (X : Mat α) : vertexMoment (auxHom α (Cfg d n) Z) X = ntr (X*Z) • 1 := by
    simpa only [moment,pass_empty] using empty (n:=n) R Z X
  rw [delta R H hm,localMatrix,loc_sum]
  simp only [he,Matrix.mul_smul,Matrix.mul_one,physical,loc_smul,loc_mul_loc]

omit [NeZero d] in
lemma sweep_identity (n : ℕ) :
    moment R Z H (univ : Finset (Fin n)) = vertexMoment (registerSweep R Z n) H := by
  simp only [moment,pass_apply,Turn.path,Turn.product,Fin.sort_univ,Turn.at_half,
    registerSweep,Gate.Ug,lI]

omit [NeZero d] in
lemma full_identity (n : ℕ) :
    vertexMoment (registerSweep R Z n) H = multiple R Z H univ +
      sumSpin (localMatrix R Z H) n + ntr (H*Z) • 1 := by
  rw [multiple,sweep_identity]
  simp only [single_identity,sumSpin,sub_add_cancel]

lemma marked_full (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (β : ℝ) (m : Mark) :
    markedPair η β (η.jcur2 (V.act v)) (fun n => vertexMoment (registerSweep R Z n) H) m =
      markedPair η β (η.jcur2 (V.act v)) (fun _ => multiple R Z H univ) m +
      markedPair η β (η.jcur2 (V.act v)) (sumSpin (localMatrix R Z H)) m := by
  have h₀ := (mark_invariant he hi β m).current he hi v (Mark.bounds m)
  rw [markedPair,markedPair,markedPair,full_identity]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,ntr_add,ntr_smul,h₀,mul_zero,add_zero]

lemma full_cancellation (he : η.h = toCfg h) (hi : Invariant V h)
    (hr : rv η.h = η.h) (v : Fin N → ℝ) (β : ℝ) (S : Scale (Kpz.ThermalState.Block.Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) *
      (markedPair η β (η.jcur2 (V.act v)) (fun n => vertexMoment (registerSweep R Z n) H) m -
       markedPair η β (η.jcur2 (V.act v)) (fun _ => multiple R Z H univ) m)) 0 := by
  refine (marked_additive he hi hr v (localMatrix R Z H) β S).congr_fun fun m => ?_
  rw [marked_full R Z H he hi,add_sub_cancel_left]

end Kpz.ThermalRegister.Response

