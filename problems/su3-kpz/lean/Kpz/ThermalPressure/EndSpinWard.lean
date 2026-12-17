import Kpz.ThermalPressure.ClosedCut

/-!
# A finite-volume Ward identity on the reflected cell chain
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare
variable (hc : width c + 1 ≤ m)

omit [NeZero m] [NeZero d] [NeZero L] in
lemma reflected_charge (L m : ℕ) (q : One d) :
    groupedReflection m L (charge q) = charge (cellSpin q m) := by
  have he : permutation Fin.revPerm (charge (L:=m*L) q) = charge q := by
    have hloc (i : Fin (m*L)) : permutation Fin.revPerm (loc i q) =
        loc (Fin.revPerm i) q := permute_loc _ _ _
    simp only [charge,map_sum,hloc,Equiv.sum_comp Fin.revPerm (fun i => loc i q)]
  rw [groupedReflection,he]
  exact charge_grouped _

def reflectedState (η : Bond (d^m)) (n : ℕ) :
    Obs d (m*(edges n+1)) →ₗ[ℂ] ℂ :=
  ((insertedMean (chainH η n) 1 1).comp (cellMap d m (edges n+1)).toLinearMap).comp
    (permutation Fin.revPerm).toLinearMap

omit [NeZero m] in
lemma reflectedState_apply (η : Bond (d^m)) (n : ℕ) (X : Obs d (m*(edges n+1))) :
    reflectedState η n X = gibbs (chainH η n) 1 (groupedReflection m _ X) := by
  simp only [reflectedState,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,
    insertedMean,LinearMap.coe_mk,AddHom.coe_mk,one_mul]
  rfl

omit [NeZero m] in
lemma reflectedState_one (η : Bond (d^m)) (n : ℕ) : reflectedState η n 1 = 1 := by
  rw [reflectedState_apply,groupedReflection,map_one,map_one,gibbs_one _ _ (chain_Hermitian ..)]

lemma reflectedState_rotation (n : ℕ) :
    rotationZero (reflectedState (Q.cellEnergy hc) n) (V.act v) := by
  intro A
  change reflectedState _ n (adM (charge (V.act v)) A) = 0
  rw [reflectedState_apply,ad_apply,groupedReflection,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,
    ← groupedReflection,reflected_charge,← ad_apply]
  exact gibbs_total_ad 0 1 _ (Q.cell_conservation hc v) _

lemma left_zero (n : ℕ) :
    gibbs (chainH (Q.cellEnergy hc) n) 1 (Q.leftTerm v c m n) = 0 := by
  have h := far_trace Q _ (reflectedState_rotation Q (hc:=hc) (n:=n))
    (reflectedState_one _ n) c (V.act v)
  rw [reflectedState_apply,V.ntr_act,mul_zero] at h
  exact h

lemma left_ward (n : ℕ) :
    let H := chainH (Q.cellEnergy hc) n
    let q := V.act v
    let A := Q.leftTerm v c m n
    let Y := cellOrder (V:=V) v m n
    gibbs H 1 (spinDeriv A Y) =
      (G.Cadj:ℂ) * ((c 0:ℂ)*ntr (q*q) - gibbs H 1 (A * charge (cellSpin q m))) := by
  intro H q A Y
  have hl : width c + 2 ≤ m*(edges n+1) := by
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right m (show 0 < edges n by unfold edges; omega)
    have := NeZero.pos m
    omega
  have he := far_ward Q v _ (reflectedState_rotation Q (hc:=hc) (n:=n))
    (reflectedState_one _ n) hl
  have ht : groupedReflection m (edges n+1) (ordered V q (m*(edges n+1))) = -Y := by
    rw [groupedReflection,show permutation Fin.revPerm (ordered V q (m*(edges n+1))) =
      -ordered V q _ from rv_ordered V v _,map_neg]
    rfl
  have hg (X Z : Obs d (m*(edges n+1))) :
      groupedReflection m _ (spinDeriv X Z) =
        spinDeriv (groupedReflection m (edges n+1) X) (groupedReflection m _ Z) := by
    simp only [groupedReflection,spinDeriv,map_smul,map_sub,map_mul]
  have hh (X Z : Obs d (m*(edges n+1))) :
      groupedReflection m _ (X*Z) =
        groupedReflection m (edges n+1) X * groupedReflection m _ Z := by
    simp only [groupedReflection,map_mul]
  dsimp only at he
  rw [reflectedState_apply,reflectedState_apply,hg,hh,reflected_charge,ht] at he
  have hn : spinDeriv A (-Y) = -spinDeriv A Y := by
    rw [spinDeriv,spinDeriv,Matrix.mul_neg,Matrix.neg_mul,← smul_neg,neg_sub_neg,neg_sub]
  change gibbs H 1 (spinDeriv A (-Y)) = _ at he
  rw [hn,gibbs_neg] at he
  rw [neg_eq_iff_eq_neg,← mul_neg,neg_sub] at he
  exact he

lemma total_pair (hn : 1 ≤ n) :
    let H := chainH (Q.cellEnergy hc) n
    let S := cellSpin (V.act v) m
    let A := Q.leftTerm v c m n
    let B := Q.rightTerm v c m n
    gibbs H 1 (A * charge S) =
      -(G.Cadj:ℂ) / 2 * gibbs H 1 (crossing S 0 (n+2) (edges n+1)) +
      canonical H (chainQ S n) B +
      canonical H (segmentSpin S (n+2) (edges n+1)) A := by
  intro H S A B
  have hr : Commute H (charge S) :=
    (Q.cellEnergy hc).HZ_comm_total (Q.cell_conservation hc v) 0 _
  have hz : gibbs H 1 A = 0 := left_zero Q v hc n
  have hc₁ : canonical H (charge S) A = gibbs H 1 (A * charge S) := by
    rw [canonical_spin hr,connected,hz,mul_zero,sub_zero,gibbs_cycle H _ _ _ hr]
  have hh := canonical_bracket H (chainQ S n) (cellOrder (V:=V) v m n)
  change canonical _ _ (spinDeriv (chainH (Q.cellEnergy hc) n) _) = _ at hh
  rw [Q.cell_order_derivative hc v hn,map_smul,map_sub,smul_eq_mul] at hh
  have hh' : (2:ℂ) * (canonical H (chainQ S n) A - canonical H (chainQ S n) B) =
      -(G.Cadj:ℂ) * gibbs H 1 (crossing S 0 (n+2) (edges n+1)) :=
    hh.trans (Q.cell_crossing hc v 1 n)
  rw [← hc₁,charge_split S (cut n),canonical_add_spin]
  have he : segmentSpin (L:=edges n+1) S 0 (cut n).val = chainQ S n :=
    (left_segment _ _).symm
  rw [he,show (cut n).val = n+2 from rfl]
  linear_combination hh' / 2

lemma left_covariance (hn : 1 ≤ n) :
    let H := chainH (Q.cellEnergy hc) n
    let q := V.act v
    let A := Q.leftTerm v c m n
    let B := Q.rightTerm v c m n
    canonical H A A = (G.Cadj:ℂ) / 2 *
      ((c 0:ℂ) * ntr (q*q) - gibbs H 1 (A * charge (cellSpin q m))) +
      canonical H A B := by
  intro H q A B
  have hh := canonical_bracket H A (cellOrder (V:=V) v m n)
  change canonical _ _ (spinDeriv (chainH (Q.cellEnergy hc) n) _) = _ at hh
  rw [Q.cell_order_derivative hc v hn,map_smul,map_sub,smul_eq_mul] at hh
  have he : (2:ℂ) * (canonical H A A - canonical H A B) =
      (G.Cadj:ℂ) * ((c 0:ℂ)*ntr (q*q) - gibbs H 1 (A * charge (cellSpin q m))) :=
    hh.trans (left_ward Q v hc n)
  linear_combination he / 2

end Kpz.ThermalPressure
