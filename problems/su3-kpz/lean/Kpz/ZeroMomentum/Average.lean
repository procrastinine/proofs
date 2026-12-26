import Kpz.Fibre.Average
import Kpz.ZeroMomentum.Channel
import Kpz.LaxChain.FibreBasic

/-!
# A frequency window from a single channel

Average the row on the full space before taking its momentum fibre.
The Ward identity uses only commutation with the dynamics, which is
preserved in this order of operations.
-/

noncomputable section

open Matrix Filter Topology MeasureTheory Kpz.Setting Kpz.CurrentBound Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace

namespace Kpz.ZeroMomentum.ChannelRow

variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {G : Gate α d} {η : Bond d} {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ}
  {κ : Type} [Fintype κ] {ν A : κ → ℝ} {c : ℂ} (X : ChannelRow G η Q q ν A c)

include X

theorem average_window (hc : η.Conserves q) (hH : qᴴ = q) (hne : q ≠ 0) (h0 : trace q = 0)
    {k : ℝ} (hk : Dk k ≠ 0) {v : ℝ} (hv : 0 ≤ v) {N : ℕ} (hN : 1 ≤ N) :
    (η.Ik q k (Set.Icc (-v) v)).toReal ≤
      2 * ‖fibOp (fejer G.Trow N) k (η.xk q k)‖ ^ 2 +
      2 * (v * N * Real.sqrt (defect q ν A k)) ^ 2 := by
  let T := fibOp (fejer G.Trow N) k
  let P := η.Pk k (Set.Icc (-v) v)
  let x := η.xk q k
  have hD : 0 < Dk k := lt_of_le_of_ne (by unfold Dk; positivity) (Ne.symm hk)
  have hT (t : ℝ) : T * η.Uf t k = η.Uf t k * T := by
    have hu : Commute G.Trow (η.U t) := ContinuousLinearMap.ext (G.Trow_U η X.telescopes t)
    exact fibOp_comm (η.fibred_U t k) (by rw [η.adjoint_U]; exact η.fibred_U (-t) k)
      (commute_fejer hu.symm N).symm.eq
  have hw := η.ward_fib hc hH hne h0 (η.specRes_Pk k) hT hv
  have hd := fibOp_fejer_sub G.Trow G.norm_Trow_le k _ (norm_ek hH hne h0 k) N hN
  have he := X.charge_defect hH hne h0 k
  unfold Gate.Tf at he
  rw [he, Real.sqrt_mul (X.defect_nonneg hH hne k), Real.sqrt_sq hD.le] at hd
  have h1 : ‖P (x - T x)‖ ≤ v * N * Real.sqrt (defect q ν A k) := by
    apply le_of_mul_le_mul_left _ hD
    exact hw.trans ((mul_le_mul_of_nonneg_left hd hv).trans_eq (by ring))
  have h2 : ‖P (T x)‖ ≤ ‖T x‖ := (η.fibreData hc h0 k).norm_P_apply_le _ measurableSet_Icc _
  rw [η.Ik_eq hc k measurableSet_Icc, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h3 : ‖P x‖ ≤ ‖T x‖ + v * N * Real.sqrt (defect q ν A k) := by
    rw [map_sub] at h1
    exact (norm_add_le (P (T x)) (P x - P (T x))).trans' (by rw [add_sub_cancel]) |>.trans (add_le_add h2 h1)
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  change _ ≤ 2 * ‖T x‖ ^ 2 + _
  nlinarith [sq_nonneg (‖T x‖ - v * N * Real.sqrt (defect q ν A k))]

end Kpz.ZeroMomentum.ChannelRow
