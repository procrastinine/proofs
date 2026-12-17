import Kpz.YangianRange.EndpointTrace
import Kpz.YangianRange.CrossingLocal

/-!
# Symmetry of each endpoint from one bulk test

For an invariant bulk Hamiltonian, a fixed end correction need
not be invariant a priori. An interior spin on the opposite side
tests each end independently, forcing invariance there too.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {k : ℕ} {U W : Obs d k} {A : Obs d (m+1)}
    {F : ∀ L, Obs d L} {v : Fin N → ℝ}

omit [NeZero d] in
private lemma end_invariant (hv : V.act v ≠ 0)
    (h : ∀ b, ∀ X : Obs d k, ntr X = 0 →
      ntr (X * adM U (sumSpin (adM (V.T b) (V.act v)) k)) = 0) :
    SpinInvariant V U := by
  apply invariant_by_basis (act_mem V v) (V.act_herm v) hv
  intro b
  let B := adM U (sumSpin (adM (V.T b) (V.act v)) k)
  have hb : ntr Bᴴ = 0 := by rw [ntr_conjTranspose,show ntr B = 0 from ad_trace ..,star_zero]
  apply sub_eq_zero.mp
  exact (ms_eq_zero (M:=B)).mp (by rw [ms,show ntr (Bᴴ * B) = 0 from h b Bᴴ hb]; rfl)

theorem PairTest.endpoint_invariant (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (ha : SpinInvariant V A)
    (he : ∀ᶠ L in atTop, F L - interval A L =
      padL d 0 L 0 k U + padL d 0 L (L-k) k W) :
    SpinInvariant V U ∧ SpinInvariant V W := by
  have hE : Ends (fun L => F L - interval A L) := ⟨k,U,W,he⟩
  have hc := Complex.ofReal_ne_zero.mpr (Crossing.metric_ne hv)
  constructor
  · apply end_invariant hv
    intro b X hx
    have hz : (V.cT:ℂ) * ntr (X * adM U (sumSpin (adM (V.T b) (V.act v)) k)) = 0 := by
      refine ht.left (k:=k) hE hx (V.ntr_T b) 0 ?_
      filter_upwards [he,eventually_ge_atTop (2*k)] with L hL hs i hi hi'
      exact Endpoint.left_pair hL ha hs hx (act_mem V v) i hi hi' b
    exact (mul_eq_zero.mp hz).resolve_left hc
  apply end_invariant hv
  intro b X hx
  have hz : -(V.cT:ℂ) * ntr (X * adM W (sumSpin (adM (V.T b) (V.act v)) k)) = 0 := by
    refine ht.right (k:=k) hE hx (V.ntr_T b) ?_
    filter_upwards [he,eventually_ge_atTop (2*k)] with L hL hs i hi hi'
    exact Endpoint.right_pair hL ha hs hx (act_mem V v) i hi hi' b
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hc)

theorem PairTest.represents (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (ha : SpinInvariant V A) (he : Ends (fun L => F L - interval A L)) :
    Represents V A F := by
  refine ⟨ha,?_,he⟩
  obtain ⟨k,U,W,h⟩ := he
  obtain ⟨hu,hw⟩ := ht.endpoint_invariant hv ha h
  filter_upwards [h,eventually_ge_atTop k] with L hL hl
  rw [sub_eq_iff_eq_add.mp hL]
  intro a
  exact ((pad_invariant (by omega) hu a).add_left (pad_invariant (by omega) hw a)).add_left
    (interval_invariant ha L a)

end Kpz.Yangian.Range
