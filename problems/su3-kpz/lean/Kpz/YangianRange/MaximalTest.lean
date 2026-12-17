import Kpz.YangianRange.SiteAlgebra
import Kpz.YangianRange.PairTransfer

/-!
# The maximal symmetry algebra passes the finite-range test

An invariant Hermitian interaction that passes in one direction
also passes in every direction of its full continuous symmetry
algebra. The latter is simple, so the root-operator criterion
applies without any assumption of maximality on the given action.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v y : Fin N → ℝ}

theorem Represents.maximal_test (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (hy : y ≠ 0) (ht : PairTest V F y) :
    ∃ (r : ℕ) (G' : LieAlg r) (W : Rep G' (Fin d)) (B : Obs d (m+1)) (w : Fin r → ℝ),
      lieImage V ≤ lieImage W ∧ W.act w = V.act v ∧ Bᴴ = B ∧ ntr B = 0 ∧
      Represents V B F ∧ SpinInvariant W B ∧ Maximal W B ∧
      ∀ u, PairTest W (interval B) u := by
  obtain ⟨B,hb,hb₀,hc,hB⟩ := ha.canonical hh hz
  obtain ⟨r,H,W,w,hw,hi,he⟩ :=
    (Compact.onsite_alg B).realize (Compact.onsite_mem hB.spin) hv
  refine ⟨r,H,W,B,w,hi,he,hb,hb₀,hB,hw.spin,hw.maximal hb hc,?_⟩
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h,W.act_zero] at he
    exact hv he.symm
  have hW := Represents.self hw.spin
  apply hW.test_all hw₀
  rw [hW.test_local,he]
  exact transfer_difference hi hw.spin (act_mem V v) ((hB.test_complex hy ht) _ (act_mem V v))

end Kpz.Yangian.Range
