import Kpz.ThermalCells.FundamentalRow

/-!
# The two-cell bond as a Taylor coefficient

Differentiate the first cell and pass the probe through the second.
Every term in the first cell then has the required number of regular
sites to its right, so the resulting coefficient is independent of
the probe.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

open Displacement

variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero m]

def insertion (m : ℕ) [NeZero m] (z : ℝ) :=
  Ad (walk Q (m:Fin (m*2)) m z) (velocity (walk Q 0 m) z)

def bulkTerms (m n : ℕ) [NeZero m] (z : ℝ) : ChainOp d (m*2) :=
  ∑ a : Fin m, Q.density (index m 2 (0,a)) n z

lemma smooth_insertion : Smooth (insertion Q m) :=
  let h := walk_smooth Q (m:Fin (m*2)) m
  let h₀ := walk_smooth Q (0 : Fin (m*2)) m
  (h.mul ((smooth_deriv h₀).mul (smooth_star h₀))).mul (smooth_star h)

lemma smooth_bulkTerms : Smooth (bulkTerms Q m n) :=
  ContDiff.sum fun _ _ => Q.smooth_density _ _

variable [NeZero d]

theorem same_insertion (hn : n+2 ≤ m) :
    Same n (insertion Q m) (fun t => siteHom (Fin d) _ (bulkTerms Q m n t)) := by
  let f := fun a : Fin m => Q.moved (index m 2 (0,a)) (m-1-a.val+m)
  let g := fun (a : Fin m) (t : ℝ) =>
    siteHom (Fin d) _ (Q.density (index m 2 (0,a)) n t)
  have he (i : Fin m) : Same n (f i) (g i) :=
    Q.same_longer _ (by omega) (by omega)
  have hg (i : Fin m) : Smooth (g i) :=
    smooth_linear ((siteHom (Fin d) _).toLinearMap.restrictScalars ℝ)
      (Q.smooth_density _ _)
  refine Same.trans (Same.of_eq ?_) ((Same.sum he (fun _ => Q.smooth_moved _ _) hg).trans
    (Same.of_eq ?_))
  · intro t
    have h := walk_motion Q (0 : Fin (m*2)) m m t
    simp only [zero_add] at h
    change Ad _ _ = _
    rw [h]
    apply sum_congr rfl
    intro i _
    unfold f
    rw [index_nat,Fin.val_zero,mul_zero,add_zero]
  · intro t
    rw [bulkTerms,map_sum]

omit [NeZero d] in
lemma bulk_coefficient (n : ℕ) :
    Complex.I • iteratedDeriv n (bulkTerms Q m n) 0 =
      ∑ a : Fin m, Q.densityAt n (index m 2 (0,a)) := by
  unfold bulkTerms
  rw [iteratedDeriv_fun_sum
    (f := fun a : Fin m => Q.density (index m 2 (0,a)) n)
    (fun i _ => smooth_at (Q.smooth_density _ _) n _),Finset.smul_sum]
  rfl

open Kpz.ThermalHierarchy

omit [NeZero d] in
theorem cell_coefficient (c : Flows) :
    ∑ n ∈ c.support, c n • (Complex.I • iteratedDeriv n (bulkTerms Q m n) 0) =
      ∑ i : Fin m, Q.flowDensity (index m 2 (0,i)) c := by
  simp only [bulk_coefficient,Finset.smul_sum]
  rw [sum_comm]
  rfl

end Kpz.Yangian.Cells
