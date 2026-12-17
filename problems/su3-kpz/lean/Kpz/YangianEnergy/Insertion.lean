import Kpz.YangianEnergy.Swap
import Kpz.YangianEnergy.Freeze

/-!
# Differentiating a periodic row

Each site contributes one term to the derivative of the transfer
matrix. Its starting point can be chosen after differentiation,
because the trace rotation lemma applies to inhomogeneous gates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {d L : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma smooth_ptr {f : ℝ → PairM α (Cfg d L)} (hf : Smooth f) :
    Smooth (fun u => ptrA (f u)) :=
  smooth_linear (ptrAL.restrictScalars ℝ) hf

lemma smooth_thA {f : ℝ → PairM α (Fin d)} (i : Fin L) (hf : Smooth f) :
    Smooth (fun u => thA i (f u)) :=
  smooth_linear ((thA i).toLinearMap.restrictScalars ℝ) hf

lemma smooth_monodromy {W : ℝ → Fin L → PairM α (Fin d)} (l : List (Fin L))
    (hW : ∀ i, Smooth (fun t => W t i)) : Smooth (fun t => monodromy (W t) l) := by
  induction l with
  | nil => exact contDiff_const (c := (1 : PairM α (Cfg d L)))
  | cons i l ih =>
    simp_rw [monodromy_cons]
    exact (smooth_thA i (hW i)).mul ih

lemma monodromy_update (R D : PairM α (Fin d)) {l : List (Fin L)} {i : Fin L}
    (hi : i ∉ l) :
    monodromy (Function.update (fun _ => R) i D) l = monodromy (fun _ => R) l := by
  exact monodromy_congr fun j hj => Function.update_of_ne (by rintro rfl; exact hi hj) _ _

lemma deriv_monodromy {R : ℝ → PairM α (Fin d)} {D : PairM α (Fin d)} {u : ℝ}
    (h : HasDerivAt R D u) {l : List (Fin L)} (hl : l.Nodup) :
    HasDerivAt (fun t => monodromy (fun _ => R t) l)
      (∑ i ∈ l.toFinset, monodromy (Function.update (fun _ => R u) i D) l) u := by
  induction l with
  | nil =>
    rw [List.toFinset_nil, sum_empty]
    exact hasDerivAt_const _ _
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    simp_rw [monodromy_cons]
    rw [Function.update_self, monodromy_update _ _ hi]
    convert! (map_deriv (thA i) h).fun_mul (ih hl) using 1
    rw [Finset.mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hne : i ≠ j := by rintro rfl; exact hi (List.mem_toFinset.mp hj)
    rw [Function.update_of_ne hne]

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

theorem smooth_R : Smooth Q.R := by
  let φ := AlgHom.id ℂ (Two d)
  have h : Smooth (Q.checked φ) := contDiff_infty.mpr (Q.checked_smooth φ)
  have e : Q.R = (fun t => swapM * Q.checked φ t) := by
    funext t
    simp only [checked, φ, AlgHom.id_apply, ← mul_assoc, swapM_mul_swapM, one_mul]
  rw [e]
  exact contDiff_const.mul h

def term (i : Fin L) (u : ℝ) : ChainOp d L :=
  ptrA (monodromy (Function.update (fun _ => Q.R u) i (deriv Q.R u)) (lI L))

theorem smooth_transfer (L : ℕ) : Smooth (Q.transfer L) :=
  smooth_ptr (smooth_monodromy (W := fun t _ => Q.R t) _ fun _ => Q.smooth_R)

theorem smooth_term (i : Fin L) : Smooth (Q.term i) := by
  apply smooth_ptr
  apply smooth_monodromy
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using smooth_deriv Q.smooth_R
  · simpa only [Function.update_of_ne h] using Q.smooth_R

theorem deriv_transfer (L : ℕ) : deriv (Q.transfer L) = fun u => ∑ i : Fin L, Q.term i u := by
  funext u
  have h := deriv_monodromy ((Q.smooth_R.differentiable (by simp)) u).hasDerivAt (lI_nodup L)
  rw [show (lI L).toFinset = univ by ext; simp [lI]] at h
  have e := ((ptrAL.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h).deriv
  exact e.trans (map_sum ptrAL _ _)

theorem commute_derivatives [NeZero d] (L m n : ℕ) (u v : ℝ) :
    Commute (iteratedDeriv m (Q.transfer L) u) (iteratedDeriv n (Q.transfer L) v) := by
  apply Commute.symm
  refine commute_iterated (Q.smooth_transfer L) (fun t => ?_) m u
  exact (commute_iterated (Q.smooth_transfer L) (Q.transfer_commute L t) n v).symm

end RationalSquare

end Kpz.Yangian
