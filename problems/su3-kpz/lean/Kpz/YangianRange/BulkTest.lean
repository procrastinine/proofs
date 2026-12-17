import Kpz.YangianRange.Representative

/-!
# The finite-range bulk criterion for invariant interactions

For a Lie-invariant interaction, the zero lower limit in a single
nonzero spin direction is equivalent to a local linear equation.
Its centered solutions in the basis directions transform in the
adjoint representation. Failure gives a linear lower bound for the
squared trace norm, valid for every sufficiently long interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {y : Fin N → ℝ}

/-- The ordered spin uses the normalization of the thermal current. -/
def PairTest (V : Rep G (Fin d)) (F : ∀ L, Obs d L) (v : Fin N → ℝ) : Prop :=
  Small (fun L => ms (adM (F L) (ordered V (V.act v) L)))

omit [NeZero d] in
lemma ordered_sum {ι : Type*} (s : Finset ι) (p : ι → One d) (L : ℕ) :
    ordered V (∑ i ∈ s, p i) L = ∑ i ∈ s, ordered V (p i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordered_eq_sites,loc_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,ordered_add,ih]

namespace Represents

variable (h : Represents V A F)

include h

theorem test_local (v : Fin N → ℝ) : PairTest V F v ↔
    Difference (adM A (ordered V (V.act v) (m+1))) :=
  small_iff_difference (ad_trace ..) (h.ordered_ends v)

theorem test_ends (v : Fin N → ℝ) : PairTest V F v ↔
    Ends (fun L => adM (F L) (ordered V (V.act v) L)) :=
  small_iff_ends (ad_trace ..) (h.ordered_ends v)

theorem test_all (hy : y ≠ 0) (ht : PairTest V F y) (v : Fin N → ℝ) : PairTest V F v :=
  (h.test_local v).mpr (one_direction h.spin hy ((h.test_local y).mp ht) v)

theorem test_failure (ht : ¬PairTest V F y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, c * (L:ℝ) ≤ ms (adM (F L) (ordered V (V.act y) L)) :=
  failure_growth (ad_trace ..) (h.ordered_ends y) (mt (h.test_local y).mpr ht)

theorem test_witness (hy : y ≠ 0) (ht : PairTest V F y) :
    ∃ B : Fin N → Obs d m, (∀ a, ntr (B a) = 0) ∧
      (∀ a, adM A (ordered V (V.T a) (m+1)) = coboundary d m (B a)) ∧
      (∀ a b, adM (sumSpin (V.T a) m) (B b) = Complex.I • ∑ c, (G.f a b c : ℂ) • B c) := by
  have hd (a : Fin N) : Difference (adM A (ordered V (V.T a) (m+1))) := by
    simpa only [V.act_single] using
      (h.test_local _).mp (h.test_all hy ht (Pi.single a 1))
  unfold Difference at hd
  choose B hB hE using hd
  refine ⟨B,hB,hE,fun a b => sub_eq_zero.mp (centered_unique ?_ ?_)⟩
  · simp only [ntr_sub,ad_trace,ntr_smul,ntr_sum,hB,mul_zero,sum_const_zero,sub_zero]
  rw [map_sub,← total_coboundary,← hE,ad_comm (h.spin a).symm.eq,total_ordered,
    ad_apply (V.T a),V.comm,ordered_smul,ordered_sum]
  simp only [ordered_smul,map_smul,map_sum,hE,sub_self]

end Represents
end Kpz.Yangian.Range
