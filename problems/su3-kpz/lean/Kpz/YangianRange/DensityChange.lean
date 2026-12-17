import Kpz.YangianRange.Density
import Kpz.YangianRange.DensityJet

/-!
# Extending a density by one crossing

All lower derivatives have moved off the auxiliary factor and have
yet to reach the new site. This leaves exactly one commutator in
the first order that can reach the site.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range

open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

namespace Density

variable [NeZero L]

def path (i : Fin L) (n : ℕ) (t : ℝ) := Row.phys (Q.density i n t)

omit [NeZero d] in
lemma path_smooth (i : Fin L) (n : ℕ) : Smooth (path Q i n) :=
  smooth_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
    (Q.smooth_density i n)

omit [NeZero d] in
lemma path_iter (i : Fin L) (n k : ℕ) :
    iteratedDeriv k (path Q i n) 0 = Row.phys (iteratedDeriv k (Q.density i n) 0) :=
  iterated_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
    (Q.smooth_density i n) k 0

lemma lower_path (i : Fin L) (hn : n+2 ≤ L) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (path Q i n) 0 = iteratedDeriv k (path Q i k) 0 := by
  have h := (Q.same_density i hn).symm.mono hk
  exact (h.trans (Q.same_longer i (m:=n+1) (by omega) (by omega))) k le_rfl

omit [NeZero d] in
def crossing (j : Fin L) (t : ℝ) := Q.placed j t * exchangeAt j

omit [NeZero d] [NeZero L] in
lemma crossing_smooth (j : Fin L) : Smooth (crossing Q j) :=
  (Q.smooth_placed j).mul contDiff_const

omit [NeZero d] [NeZero L] in
lemma crossing_zero (j : Fin L) : crossing Q j 0 = 1 := by
  rw [crossing, Q.placed_zero, exchangeAt_square]

omit [NeZero L] in
lemma crossing_deriv (j : Fin L) :
    deriv (crossing Q j) 0 = -Complex.I • thA j (Kpz.Yangian.flip Q.h8) := by
  have ht := ((smooth_diff (Q.smooth_placed j) 0).mul_const (exchangeAt (d:=d) j)).deriv
  have he := iterated_linear ((thA (α:=Fin d) (d:=d) j).toLinearMap.restrictScalars ℝ)
    Q.smooth_R 1 0
  rw [iteratedDeriv_one, iteratedDeriv_one] at he
  have hp := Q.core_zero
  rw [Q.regular, swapM_herm] at hp
  exact ht.trans (by
    rw [show deriv (Q.placed j) 0 = thA j (deriv Q.R 0) from he,
      exchangeAt, ← map_mul, hp, map_smul])

omit [NeZero d] in
lemma fresh (i j : Fin L) (hj : j ∉ Periodic.segment i (k+2)) (t u : ℝ) :
    Commute (crossing Q j t) (path Q i k u) := by
  have hp (r : ℝ) : Commute (Q.placed j r) (path Q i k u) :=
    (commute_siteHom_thA (fun a b => ((Q.local_density i k u).away hj _).symm.eq) _).symm
  have hs := hp 0
  rw [Q.placed_zero] at hs
  exact (hp t).mul_left hs

lemma moved_change (i : Fin L) (hn : n+2 ≤ L) :
    let j := i + ((n+1:ℕ) : Fin L)
    iteratedDeriv (n+1) (Q.moved i (n+1)) 0 = iteratedDeriv (n+1) (path Q i n) 0 +
      ((n+1:ℕ):ℂ) • adM (-Complex.I • thA j (Kpz.Yangian.flip Q.h8))
        (iteratedDeriv n (path Q i n) 0) := by
  intro j
  rw [← crossing_deriv]
  refine Same.first_change (Q.same_density i hn) (Q.smooth_moved i _)
    (path_smooth Q i _) (crossing_smooth Q j) (crossing_zero Q j) ?_ ?_
  · intro t
    rw [Q.moved_succ, path, Row.phys, Q.pure_density i hn, crossing]
    change Q.placed j t * _ * (Q.placed j t)ᴴ * (Q.placed j t * exchangeAt j) =
      Q.placed j t * exchangeAt j * (exchangeAt j * _ * exchangeAt j)
    simp only [mul_assoc]
    rw [← mul_assoc (Q.placed j t)ᴴ, (Q.placed_unitary j t).1,
      ← mul_assoc (exchangeAt j) (exchangeAt j), exchangeAt_square, one_mul, one_mul]
  · intro k hk t
    rw [lower_path Q i hn hk.le]
    have hj : j ∉ Periodic.segment i (k+2) :=
      fun h => last_fresh i (show n+1 < L by omega)
        (segment_mono i (show k+2 ≤ n+1 by omega) h)
    exact commute_iterated (path_smooth Q i k) (fresh Q i j hj t) k 0

end Density
end Kpz.Yangian.Range
