import Kpz.Fluctuation.RowAction
import Kpz.Setting.Reflect
import Kpz.Experiment.FiniteChain

/-!
# Spatial reflection and physical time on the local algebra

Reflection is exact on a centred interval. Finite-volume time
evolution is also exact there, and tends in norm to the given
infinite-volume dynamics as the interval grows. Both transformations
therefore admit the required finite comparisons.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

def extent (b : ℤ) (n j : ℕ) := b.natAbs + n + j

lemma box_fits (b : ℤ) (n j : ℕ) :
    (b + extent b n j).toNat + n ≤ 2 * extent b n j + 1 := by
  unfold extent
  omega

def inBox (b : ℤ) (n j : ℕ) :
    ChainOp d n →⋆ₐ[ℂ] ChainOp d (2*extent b n j+1) :=
  padStar (box_fits b n j) (-(extent b n j:ℤ))

lemma box_emb (b : ℤ) (j : ℕ) (X : ChainOp d n) :
    emb (-(extent b n j:ℤ)) _ (inBox b n j X) = emb b n X := by
  rw [inBox,padStar_apply,emb_padL (box_fits b n j),
    show -(extent b n j:ℤ)+(b+extent b n j).toNat=b by unfold extent; omega]

def reflection (d : ℕ) [NeZero d] : Hs d →L[ℂ] Hs d :=
  Rf.toContinuousLinearEquiv.toContinuousLinearMap

def reverseSites (d n : ℕ) : ChainOp d n →⋆ₐ[ℂ] ChainOp d n :=
  { (Matrix.reindexAlgEquiv ℂ ℂ (revC (d:=d) n).symm).toAlgHom with
    map_star' := fun _ => rfl }

def reflectedBox (d : ℕ) [NeZero d] (b : ℤ) (n : ℕ) : Comparison d n where
  space := Cfg d (2*extent b n 0+1)
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  source := (reverseSites d _).comp (inBox b n 0)
  target := inBox b n 0

theorem reflection_realized : Realized (reflection d) := by
  refine ⟨fun x => Rf.norm_map x,fun b n =>
    ⟨fun _ => reflectedBox d b n,fun X Y => ?_⟩⟩
  suffices (reflectedBox d b n).gap X Y = ‖Rf (emb b n X)-emb b n Y‖ by
    rw [← show Rf (emb b n X) = reflection d (emb b n X) from rfl,← this]
    exact tendsto_const_nhds
  change normalizedHS (rv (inBox b n 0 X)-inBox b n 0 Y) = _
  rw [normalizedHS_eq_nrmA,← norm_emb (-(extent b n 0:ℤ)),emb_sub,← Rf_emb,box_emb,box_emb]

lemma finite_time_gap (b : ℤ) (j : ℕ) (t : ℝ) (X Y : ChainOp d n) :
    (across (inBox b n j) ⟨_,spinUnitary_mem_unitary t⟩).gap X Y =
    ‖UΛ (-(extent b n j:ℤ)) (2*extent b n j+1) t (emb b n X) - emb b n Y‖ := by
  rw [across_gap]
  simp only [spinUnitary_adjoint]
  rw [normalizedHS_eq_nrmA,← norm_emb (-(extent b n j:ℤ)),emb_sub]
  change ‖emb _ _ (heisenberg t (inBox b n j X)) - _‖ = _
  rw [← UΛ_emb_heisenberg,box_emb,box_emb]

theorem time_realized (t : ℝ) : Realized (U (d:=d) t) := by
  refine ⟨(swapBond d).norm_U t,fun b n =>
    ⟨fun j => across (inBox b n j) ⟨_,spinUnitary_mem_unitary t⟩,fun X Y => ?_⟩⟩
  simp only [finite_time_gap]
  have ht : Tendsto (extent b n) atTop atTop := tendsto_atTop_mono
    (f:=id) (fun _ => Nat.le_add_left _ _) tendsto_id
  exact ((((swapBond d).tendsto_UΛ t (emb b n X)).comp ht).sub_const (emb b n Y)).norm

lemma reflected_block (b : ℤ) (n : ℕ) (q : Mat (Fin d)) :
    Rf (qL q b n) = qL q (1-b-n) n := by
  rw [qL,map_sum]
  simp only [Rf_qv]
  rw [← sum_range_reflect (fun i : ℕ => qv q (-(b+i))) n]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    congr 1
    omega

theorem reflection_strong : Propagates (fun _ => reflection d) := by
  refine OnBlocks.propagates (fun _ => reflection_realized) ?_
  intro b L q hb hL _ ht
  have h := strong_field (((located_const 1).sub hb).sub hL.located) hL ht
  refine h.congr (Eventually.of_forall fun N => ?_)
  change _ = Rf (field q b L N)
  rw [field,field,map_smul,reflected_block]

end Kpz.Fluctuation
