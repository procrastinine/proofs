import Kpz.YangianRange.Testing
import Kpz.YangianRange.DensityCommutation
import Kpz.YangianEnergy.OpenMotion
import Kpz.YangianEnergy.CellSupport

/-!
# Each density in the rational hierarchy passes the ordered-pair test

The boost with an open cut gives a representative whose commutator
with the ordered spin is supported near the two ends. For an interior
test matrix the difference between representatives drops out by trace
cyclicity. Testing against an interior translate recovers the exact
local difference equation for the canonical density.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Periodic

variable {X Y S : Obs d L}

lemma remote [NeZero L] (hx : Row.Interior (r+1) X) (hy : Periodic.Around (0:Fin L) r Y) :
    Commute Y X := by
  apply Cells.disjoint_comm
  intro i
  by_cases hl : i.val < r+1
  · exact Or.inr (hx.1 i hl)
  by_cases hr : L-(r+1) ≤ i.val
  · exact Or.inr (hx.2 i hr)
  exact Or.inl (hy.avoid _ (Apart.of_interval (by omega) (by omega)))

omit [NeZero d] in
lemma trace_replace {Z : Obs d L} (he : adM Y X = adM Z X) (S : Obs d L) :
    ntr (X * adM Y S) = ntr (X * adM Z S) := by
  rw [← ntr_ad_swap,← ntr_ad_swap,ad_skew X Y,ad_skew X Z,he]

namespace Density

variable (Q : RationalSquare V)

lemma compare_free [NeZero L] (hL : 4 ≤ L) (hn : n+2 ≤ L)
    (hx : Row.Interior (2*n+3) X) :
    adM (interval (Density Q n) L) X = adM (Q.freeCharge hL n) X := by
  rw [interior_interval Q hn (hx.weaken (by omega))]
  have he := (remote hx (Q.free_difference hL hn)).eq
  rw [Matrix.sub_mul,Matrix.mul_sub] at he
  rw [ad_apply,ad_apply,sub_eq_sub_iff_add_eq_add]
  rw [sub_eq_sub_iff_add_eq_add] at he
  exact he.trans (add_comm _ _)

theorem weak_ordered (n : ℕ) (v : Fin N → ℝ) :
    WeakEnd (interval (adM (Density Q n) (ordered V (V.act v) (n+2)))) := by
  refine ⟨2*n+3,?_⟩
  filter_upwards [eventually_ge_atTop (n+4)] with L hl i hi hi' X hx hp
  let : NeZero L := ⟨by omega⟩
  have hL : 4 ≤ L := by omega
  have hn : n+2 ≤ L := by omega
  have he := compare_free Q hL hn hx.adjoint
  rw [← ordered_interval _ (invariant Q n) v L,trace_replace he,ad_skew (Q.freeCharge hL n),
    Matrix.mul_neg]
  rw [show ntr (-(Xᴴ * adM (ordered V (V.act v) L) (Q.freeCharge hL n))) =
      -ntr (Xᴴ * adM (ordered V (V.act v) L) (Q.freeCharge hL n)) by
    rw [ntr,ntr,trace_neg,mul_neg],
    ntr_orth hp ((Q.free_ordered hL hn v).avoid i (Apart.of_interval (by omega) (by omega))),
    neg_zero]

theorem test (n : ℕ) (v : Fin N → ℝ) : PairTest V (interval (Density Q n)) v :=
  ((Represents.self (invariant Q n)).test_local v).mpr
    ((weak_ordered Q n v).difference (ad_trace ..))

theorem ordered_ends (n : ℕ) (v : Fin N → ℝ) :
    Ends (fun L => adM (interval (Density Q n) L) (ordered V (V.act v) L)) :=
  ((Represents.self (invariant Q n)).test_ends v).mp (test Q n v)

end Density
end Kpz.Yangian.Range
