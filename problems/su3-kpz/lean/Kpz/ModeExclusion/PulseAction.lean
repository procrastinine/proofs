import Kpz.ModeExclusion.PulseDefect

/-!
# Evolution of dual tests

A unitary operator on the tracial Hilbert space acts on the trace
space by precomposition, provided the operator and its adjoint both
preserve bounded tests. This holds for unitary rows of any local gate.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}
open Kpz.CurrentBound Kpz.Rows.Gate Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalCurrent (norm_spin norm_register)
open Kpz.ThermalTransport (sweep_norm sweep_op)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Gate ι d)

lemma Limited.row (hx : Limited K x) : Limited K (G.Trow x) := by
  refine Limited.extend G.Trow.continuous (fun a L X hX => ?_) hx
  apply Limited.tendsto (tendsto_EL_box (G.Trow (emb a L X)))
  filter_upwards [eventually_ge_atTop (a.natAbs + L)] with n hn
  let j := (a + n).toNat
  have hj : j+L ≤ 2*n+1 := by unfold j;omega
  have h : emb a L X ∈ HL (Set.Iic (-(n:ℤ)+((2*n+1:ℕ):ℤ)-1)) :=
    HL_mono ((Iv_subset_Iic a L).trans (Set.Iic_subset_Iic.mpr (by omega))) (emb_mem _ _)
  rw [G.EL_Trow h]
  apply Limited.localMatrix
  refine (sweep_op _ _).trans ?_
  have ht := Experiment.norm_padL_le hj (-(n:ℤ)) X
  rw [padL_apply,show -(n:ℤ)+j = a by unfold j;omega] at ht
  exact ht.trans hX

lemma reverse_op (X : Obs d L) : ‖G.TcA X‖ ≤ ‖X‖ := by
  have h : (G.Ug (r := L))ᴴᴴ * G.Ugᴴ = 1 := by
    rw [conjTranspose_conjTranspose,G.Ug_unitary.2]
  have hs := sweep_norm h (siteHom ι _ X)
  rw [conjTranspose_conjTranspose] at hs
  exact (norm_ptrA _).trans (hs.trans (norm_siteHom _ _))

lemma Limited.rowA (hx : Limited K x) : Limited K (G.TrowA x) := by
  refine Limited.extend G.TrowA.continuous (fun a L X hX => ?_) hx
  apply Limited.tendsto (tendsto_EL_box (G.TrowA (emb a L X)))
  filter_upwards [eventually_ge_atTop (a.natAbs + L)] with n hn
  let j := (a + n).toNat
  have hj : j+L ≤ 2*n+1 := by unfold j;omega
  have h : emb a L X ∈ HL (Set.Ici (-(n:ℤ))) :=
    HL_mono (fun i (hi : i ∈ Iv a L) => show -(n:ℤ) ≤ i from le_trans (by omega : -(n:ℤ) ≤ a) hi.1)
      (emb_mem _ _)
  rw [G.EL_TrowA h]
  apply Limited.localMatrix
  refine (reverse_op _ _).trans ?_
  have ht := Experiment.norm_padL_le hj (-(n:ℤ)) X
  rw [padL_apply,show -(n:ℤ)+j = a by unfold j;omega] at ht
  exact ht.trans hX

/-- Preservation of the ball used for testing the trace norm, in
both time directions. -/
structure Regular (T : Hs d →L[ℂ] Hs d) : Prop where
  unit : T ∈ unitary (Hs d →L[ℂ] Hs d)
  forwards : ∀ x, Limited 1 x → Limited 1 (T x)
  backwards : ∀ x, Limited 1 x → Limited 1 (star T x)

namespace Regular

variable {T : Hs d →L[ℂ] Hs d} (h : Regular T)

theorem row (hG : G.Trow ∈ unitary (Hs d →L[ℂ] Hs d)) : Regular G.Trow :=
  ⟨hG,fun _ => Limited.row G,fun _ => Limited.rowA G⟩

include h in
theorem flip : Regular (star T) := by
  refine ⟨Unitary.star_mem h.unit,h.backwards,?_⟩
  rw [star_star]
  exact h.forwards

include h in
theorem left_inv (x : Hs d) : star T (T x) = x :=
  DFunLike.congr_fun h.unit.1 x

include h in
theorem right_inv (x : Hs d) : T (star T x) = x :=
  DFunLike.congr_fun h.unit.2 x

include h in
theorem norm_eq (x : Hs d) : ‖T x‖ = ‖x‖ :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mpr h.unit.1 x

def pull (h : Regular T) : ContinuousMap (Test d) (Test d) where
  toFun z := ⟨star T z.val,h.backwards _ z.property⟩
  continuous_toFun := ((star T).continuous.comp continuous_subtype_val).subtype_mk _

def act (h : Regular T) : TraceSpace d →ₗᵢ[ℂ] TraceSpace d where
  toLinearMap := (BoundedContinuousFunction.compContinuousCLM ℂ ℂ h.pull).toLinearMap
  norm_map' f := by
    refine le_antisymm (BoundedContinuousFunction.norm_compContinuous_le f h.pull) ?_
    rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro z
    let w : Test d := ⟨T z.val,h.forwards _ z.property⟩
    have hw : h.pull w = z := Subtype.ext (h.left_inv _)
    exact (show ‖f z‖ = ‖f (h.pull w)‖ by rw [hw]).trans_le
      ((f.compContinuous h.pull).norm_coe_le_norm w)

theorem act_apply (f : TraceSpace d) (z : Test d) :
    h.act f z = f (h.pull z) := rfl

theorem act_observe (x : Hs d) : h.act (observe d x) = observe d (T x) := by
  ext1 z
  change ⟪star T z.val,x⟫_ℂ = ⟪z.val,T x⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

end Regular

end Kpz.ModeExclusion.Quantum
