import Kpz.YangianRange.DensityCommutation
import Kpz.YangianRange.DensityExtension
import Kpz.YangianRange.DensityProjection
import Kpz.YangianRange.Bond
import Kpz.YangianRange.Span

/-!
# The leading term of each conserved density

After removing terms that miss either endpoint, the density at order
n is the n-fold attachment of the centered bond times n! i^n. In
particular every nominal range is attained, for all regular hierarchies
with a nonzero spin direction.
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

lemma short_zero (n : ℕ) :
    topPart (Complex.I • iteratedDeriv (n+1) (Q.density (0:Fin (n+3)) n) 0) = 0 := by
  have hj : Fin.last (n+2) ∉ Periodic.segment (0:Fin (n+3)) (n+2) := by
    have he : (0:Fin (n+3)) + ((n+2:ℕ) : Fin (n+3)) = Fin.last (n+2) := by
      rw [zero_add]
      exact Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_last])
    rw [← he]
    exact last_fresh _ (by omega)
  apply endsPart_right
  intro a b
  have hc := commute_iterated (Q.smooth_density (0:Fin (n+3)) n)
    (fun t => (Q.local_density _ n t).away hj (eu a b)) (n+1) 0
  exact (hc.symm.smul_left Complex.I).eq

private lemma final_pair {i j : Fin (n+3)} (h : i ≠ j)
    (hi : i = (Fin.last (n+1)).castSucc) (hj : j = (Fin.last (n+1)).succ) :
    pair h Q.h8 = padL d 0 (n+3) (n+1) 2 (toCfg Q.h8) := by
  subst i j
  exact pair_place _ _

theorem top (n : ℕ) :
    topPart (Density Q (n+1)) =
      (((n+1:ℕ):ℂ)*Complex.I) • dRight (topPart (toCfg Q.h8)) (n+1) (topPart (Density Q n)) := by
  let i : Fin (n+3) := 0
  have hi : i + ((n+1:ℕ) : Fin (n+3)) = (Fin.last (n+1)).castSucc := by
    unfold i
    rw [zero_add]
    exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_castSucc,Fin.val_last])
  have hj : i + ((n+2:ℕ) : Fin (n+3)) = (Fin.last (n+1)).succ := by
    unfold i
    rw [zero_add]
    exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_succ,Fin.val_last])
  have hn : i + ((n+1:ℕ) : Fin (n+3)) ≠ i + ((n+2:ℕ) : Fin (n+3)) := by
    rw [hi, hj]
    intro he
    simpa using congrArg Fin.val he
  have he := extension Q i (by omega) hn
  have hs : Q.densityAt n i = prefixPad (Density Q n) :=
    (start Q n (show n+2 ≤ n+3 by omega)).symm
  rw [hs, final_pair Q hn hi hj] at he
  change topPart (Q.densityAt (n+1) i) = _
  rw [he, ← top_attach, dRight_apply, topPart, topPart, map_add,
    show endsPart _ _ (Complex.I • _) = _ from short_zero Q n, zero_add,
    map_smul, map_smul, map_neg, mul_smul, neg_smul, smul_neg, smul_neg, smul_neg]

theorem balanced (n : ℕ) :
    Balanced (topPart (toCfg Q.h8)) (topPart (Density Q n)) :=
  (Represents.self (invariant Q n)).balanced (spin_cfg.mpr Q.invariant)
    (interior_commutes Q n)

theorem coefficient (n : ℕ) :
    topPart (Density Q n) =
      ((n.factorial:ℂ)*Complex.I^n) • highest (topPart (toCfg Q.h8)) n := by
  induction n with
  | zero => simp [zero Q, highest]
  | succ n ih =>
    have hb := balanced Q n
    rw [top, ← show dLeft _ _ _ = _ from hb, ih, map_smul, smul_smul, highest,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    congr 1
    ring

theorem family {v : Fin N → ℝ} (hv : V.act v ≠ 0) :
    ConservedFamily V (toCfg Q.h8) (Density Q) where
  spin := invariant Q
  herm := herm Q
  conserved := interior_commutes Q
  top n := by
    rw [coefficient]
    exact smul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne')
      (pow_ne_zero n Complex.I_ne_zero)) ((rigid_rational Q hv).generates n).2.2.2

end Density
end Kpz.Yangian.Range
