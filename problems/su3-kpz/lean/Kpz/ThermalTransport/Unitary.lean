import Kpz.ThermalTransport.RightDecay

/-!
# Surjectivity of the thermal row

To construct a preimage of a local vector, sweep it backwards on a
finite interval and then trace the register. Its forward thermal image
differs from the target by at most a fixed multiple of the finite
reverse residual. This proves unitarity and identifies the actual
backward approximants to the adjoint, also for asymmetric interactions.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProduct

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d r : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}
    {G : GibbsLimit η β}

def Train.price (T : Train η R) (β : ℝ) :=
  correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B)

omit [Nonempty α] in
theorem Train.price_nonneg (T : Train η R) (β : ℝ) : 0 ≤ T.price β := by
  unfold Train.price
  positivity

namespace GibbsLimit.Row

variable (A : G.Row R) (T : Train η R) {v : Loc d}

theorem reverse_error (hv : Supported v r) (k : ℕ) :
    ‖G.form.embed v - A.op (G.form.embed (finiteReverse R v (k+1+r)))‖ ≤
      T.price β * ‖boxMatrix r v‖ * reverseStep η β R k := by
  have hv' := hv.grow (s := k+1+r) (by omega)
  have h := A.compare T hv' (finiteReverse_test R
    (show Test (k+1+r) ‖boxMatrix (k+1+r) v‖ v from ⟨hv',le_rfl⟩)).support
  unfold finiteReverse at h
  rw [boxMatrix_vector] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (backward_fresh hv k) (T.price_nonneg β))

theorem reverse_adjoint_error (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hv : Supported v r) (k : ℕ) :
    ‖(A.op†) (G.form.embed v) - G.form.embed (finiteReverse R v (k+1+r))‖ ≤
      T.price β * ‖boxMatrix r v‖ * reverseStep η β R k := by
  rw [mul_assoc]
  exact (A.adjoint_error T hi (hv.grow (by omega))).trans
    (mul_le_mul_of_nonneg_left (backward_fresh hv k) (T.price_nonneg β))

include T in
theorem reverse_limit (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hs : Summable (reverseWeight η β R))
    (hv : Supported v r) : Tendsto (fun k => G.form.embed (finiteReverse R v (k+1+r)))
      atTop (𝓝 ((A.op†) (G.form.embed v))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (reverseStep_limit hs).const_mul (T.price β * ‖boxMatrix r v‖)
  rw [mul_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le
    (A.reverse_adjoint_error T hi hv k)) hh

include T in
theorem surjects (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hs : Summable (reverseWeight η β R))
    (x : G.form.H) : A.op ((A.op†) x) = x := by
  refine DenseRange.induction_on G.form.dense x
    (isClosed_eq (A.op.continuous.comp (A.op†).continuous) continuous_id) ?_
  intro v
  obtain ⟨r,hr⟩ := v.2
  have h := A.op.continuous.continuousAt.tendsto.comp (A.reverse_limit T hi hs
    (show Supported v r from hr))
  have hh := (reverseStep_limit hs).const_mul (T.price β * ‖boxMatrix r v‖)
  rw [mul_zero] at hh
  apply tendsto_nhds_unique h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le
    (A.reverse_error T hr k)) hh

include T in
theorem unitary_of_suffix {C c L : ℝ} (ha : R.Absorbs C c L) (hb : SuffixDecay R C c L)
    (hc : 0 < c) (hL : 0 < L) :
    A.op ∈ unitary (G.form.H →L[ℂ] G.form.H) := by
  have hi := (fresh_of_absorbs η β ha hc hL).buffered.isometry T G A
  have hs := reverseWeight_summable η β hb hc hL
  rw [Unitary.mem_iff,ContinuousLinearMap.star_eq_adjoint]
  exact ⟨(ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 hi,
    ContinuousLinearMap.ext (A.surjects T hi hs)⟩

include T in
theorem unitary_of_absorbs {C c L : ℝ} (ha : R.Absorbs C c L)
    (hb : (Profile.inverseGate R).Absorbs C c L) (hc : 0 < c) (hL : 0 < L) :
    A.op ∈ unitary (G.form.H →L[ℂ] G.form.H) :=
  A.unitary_of_suffix T ha (suffix_of_inverse R hb) hc hL

end GibbsLimit.Row

namespace GibbsLimit.PhysicalCut

variable {q : Yangian.One d}

theorem unitary_of_absorbs (C : G.PhysicalCut q) (T : Train η R)
    (h : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
      (𝓝 (C.T (G.form.embed a))))
    {M c L : ℝ} (ha : R.Absorbs M c L) (hb : (Profile.inverseGate R).Absorbs M c L) (hc : 0 < c) (hL : 0 < L) :
    C.T ∈ unitary (G.form.H →L[ℂ] G.form.H) :=
  (C.row h).unitary_of_absorbs T ha hb hc hL

end GibbsLimit.PhysicalCut
end Kpz.ThermalTransport
