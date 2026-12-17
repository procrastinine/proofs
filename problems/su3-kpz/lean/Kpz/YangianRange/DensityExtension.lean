import Kpz.YangianRange.DensityChange
import Kpz.ThermalCells.JetConjugation

/-!
# One more site in a density of the hierarchy

Commuting the last swap through the differentiated expression turns
the auxiliary derivative into the physical bond. The other term is
already supported on a shorter interval.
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

open Displacement Row

variable [NeZero L]

omit [NeZero d] [NeZero L] in
lemma exchange_ad (j : Fin L) (X Y : register d L) :
    exchangeAt j * adM X Y * exchangeAt j =
      adM (exchangeAt j * X * exchangeAt j) (exchangeAt j * Y * exchangeAt j) := by
  rw [ad_apply, ad_apply, mul_sub, sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (exchangeAt j) (exchangeAt j), exchangeAt_square, one_mul,
    ← mul_assoc (exchangeAt j) (exchangeAt j), exchangeAt_square, one_mul]

lemma move_derivative (i : Fin L) (hn : n+2 ≤ L) (k : ℕ) :
    let j := i + ((n+1:ℕ) : Fin L)
    exchangeAt j * iteratedDeriv k (Q.moved i n) 0 * exchangeAt j =
      iteratedDeriv k (path Q i n) 0 := by
  intro j
  have he : (fun t => Ad (exchangeAt j) (Q.moved i n t)) = path Q i n := by
    funext t
    rw [Ad,exchangeAt_star]
    exact (Q.pure_density i hn t).symm
  have hh := Ad_derivative (exchangeAt j) (Q.smooth_moved i n) k
  rw [he, Ad, exchangeAt_star] at hh
  exact hh.symm

lemma fresh_derivative (i j : Fin L) (hj : j ∉ Periodic.segment i (n+2)) (k : ℕ) :
    exchangeAt j * iteratedDeriv k (path Q i n) 0 * exchangeAt j =
      iteratedDeriv k (path Q i n) 0 := by
  have he : (fun t => Ad (exchangeAt j) (path Q i n t)) = path Q i n := by
    funext t
    have hp := Q.fresh_density i j hj t 0
    rw [Q.placed_zero] at hp
    exact hp
  have hh := Ad_derivative (exchangeAt j) (path_smooth Q i n) k
  rw [he, Ad, exchangeAt_star] at hh
  exact hh.symm

lemma extension (i : Fin L) (hn : n+3 ≤ L)
    (hij : i + ((n+1:ℕ) : Fin L) ≠ i + ((n+2:ℕ) : Fin L)) :
    Q.densityAt (n+1) i =
      Complex.I • iteratedDeriv (n+1) (Q.density i n) 0 +
      ((n+1:ℕ):ℂ) • (-Complex.I • adM (pair hij Q.h8) (Q.densityAt n i)) := by
  let j := i + ((n+2:ℕ) : Fin L)
  have hj : j ∉ Periodic.segment i (n+2) := last_fresh i (by omega)
  have hh := move_derivative Q i (n:=n+1) hn (n+1)
  dsimp only at hh
  rw [moved_change Q i (by omega), mul_add, add_mul, fresh_derivative Q i _ hj,
    mul_smul_comm, smul_mul_assoc, exchange_ad, fresh_derivative Q i _ hj, mul_smul_comm,
    smul_mul_assoc, exchangeAt_flip hij, path_iter, path_iter, path_iter, ad_smul_left] at hh
  erw [phys_ad] at hh
  have hv := congrArg (fun Z => Complex.I • Z) hh.symm
  rw [smul_add, smul_comm Complex.I ((n+1:ℕ):ℂ),
    smul_comm Complex.I (-Complex.I)] at hv
  apply siteHom_injective (α:=Fin d)
  unfold phys at hv
  simpa only [RationalSquare.densityAt, map_add, map_smul] using hv

end Density
end Kpz.Yangian.Range
