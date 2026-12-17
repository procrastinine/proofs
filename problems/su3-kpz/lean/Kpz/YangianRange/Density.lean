import Kpz.YangianRange.RowConservation
import Kpz.YangianRange.Projected
import Kpz.ThermalCells.Naturality
import Kpz.YangianEnergy.Invariance
import Kpz.YangianEnergy.Hamiltonian
import Kpz.Setting.Shift

/-!
# Local densities of the hierarchy on their minimal intervals

A density at any position away from the cut is exactly a translate
of one fixed matrix. This also identifies the zeroth density in the
normalization of the two-site test.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range

open Periodic Cells Block

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

/-- Density at order n on an interval of n+2 sites. -/
def Density (n : ℕ) : Obs d (n+2) := Q.densityAt n 0

namespace Density

lemma zero : Density Q 0 = toCfg Q.h8 := by
  have he := pair_place (d:=d) (0 : Fin 1) Q.h8
  rw [Density, Q.densityAt_zero _ (by decide)]
  exact he.trans (padL_self 0 2 _)

lemma herm (n : ℕ) : (Density Q n)ᴴ = Density Q n :=
  Q.densityAt_herm _ _

lemma invariant (n : ℕ) : SpinInvariant V (Density Q n) :=
  fun a => Q.densityAt_spin n _ a

variable {o : ℕ}

def window (d : ℕ) [NeZero d] (h : o+m ≤ L) : Obs d m →ₐ[ℂ] Obs d L :=
  AlgHom.ofLinearMap (padL d 0 L o m) (padL_one _ _ _ _) (padL_mul h 0)

lemma aligned [NeZero m] [NeZero L] (h : o+m ≤ L) (i : Fin L) (hi : i.val = o) :
    Agree (window d h) (AlgHom.id ℂ (Obs d L)) 0 i m := by
  intro k hk A
  change padL d 0 L o m (loc ((0:Fin m)+(k:Fin m)) A) = loc (i+(k:Fin L)) A
  apply padL_loc h
  rw [zero_add, Fin.val_add, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < L by omega),
    Nat.mod_eq_of_lt (show i.val+k < L by omega), hi]

lemma at_site [NeZero L] (n : ℕ) (i : Fin L) (h : i.val+(n+2) ≤ L) :
    padL d 0 L i.val (n+2) (Density Q n) = Q.densityAt n i :=
  densityAt_agree Q (aligned h i rfl) le_rfl le_rfl (by omega)

lemma start [NeZero L] (n : ℕ) (h : n+2 ≤ L) :
    padL d 0 L 0 (n+2) (Density Q n) = Q.densityAt n 0 :=
  at_site Q n 0 (by simp; exact h)

end Density
end Kpz.Yangian.Range
