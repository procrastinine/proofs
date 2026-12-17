import Kpz.ThermalRegister.CutImagEnd

/-!
# Moving an imaginary-time average through a sweep

For a uniformly bounded input with a fixed radius of support, the
commutation error vanishes even in operator norm. This applies in both
orientations and gives the corresponding limiting thermal bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

open Filter
open scoped Topology

variable [Nonempty α] [Nonempty γ] (β : ℝ) {X : CutSeries γ d}

lemma FixedEnds.average_insert {W : Train η S} (h : W.FixedEnds)
    (b : Bool) (hx : LocalCut X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
    ‖Auxiliary.imagAverage (T.paired W b (edges n) (n+2)) β (insertSide R b (n+2) (X n)) -
      insertSide R b (n+2) (W.imagAverage β n (X n))‖ ≤ ε := by
  obtain ⟨r,hr⟩ := hx.support
  obtain ⟨M,hM⟩ := hx.bound
  let C := imagTail η β (W.B+2*‖η.h‖) T.B 2 (r+1)
  have hc : 0 < C := imagTail_pos _ _ _ _ _ _
  have ht : Tendsto (fun n : ℕ => M*C*(1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).const_mul (M*C)
  have hlim : Tendsto (fun n : ℕ => n+1-(r+1)+1) atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop (k+r)).mono fun _ _ => by omega
  filter_upwards [hr,hM,eventually_ge_atTop (r+1),
    (ht.comp hlim).eventually (gt_mem_nhds hε)] with n ha hm hn hle
  exact (h.remote_average T b (by omega) hn (ha.weaken (Nat.le_succ _)) β).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hc.le)
      (by positivity)).trans hle.le)

lemma FixedEnds.average_right {W : Train η S} (h : W.FixedEnds) (hx : LocalCut X) :
    (T.combine W).NormBound β (fun n =>
      (T.combine W).imagAverage β n (includeRight R (n+2) (X n)) -
      includeRight R (n+2) (W.imagAverage β n (X n))) 0 := by
  intro ε hε
  rw [zero_add]
  filter_upwards [h.average_insert T β true hx ε hε] with n hn
  exact ((T.combine W).rms_le β n _).trans hn

lemma FixedEnds.average_prepend {W : Train η S} (h : W.FixedEnds) (hx : LocalCut X) :
    (T.append W).NormBound β (fun n =>
      (T.append W).imagAverage β n (insertSide R false (n+2) (X n)) -
      insertSide R false (n+2) (W.imagAverage β n (X n))) 0 := by
  intro ε hε
  rw [zero_add]
  filter_upwards [h.average_insert T β false hx ε hε] with n hn
  exact ((T.append W).rms_le β n _).trans hn

lemma FixedEnds.average_left {W : Train η S} (h : W.FixedEnds) (hx : LocalCut X) :
    (W.combine T).NormBound β (fun n =>
      (W.combine T).imagAverage β n (includeLeft R (n+2) (X n)) -
      includeLeft R (n+2) (W.imagAverage β n (X n))) 0 := by
  intro ε hε
  rw [zero_add]
  filter_upwards [h.average_insert T β false hx ε hε] with n hn
  apply ((W.combine T).rms_le β n _).trans
  let e := Equiv.prodComm γ α
  rw [← relabel_norm e,map_sub]
  have he (H A : Joint (γ × α) d (edges n+1)) :
      relabel e (Auxiliary.imagAverage H β A) =
        Auxiliary.imagAverage (relabel e H) β (relabel e A) :=
    imagAverage_hom (relabel e).toAlgHom H β A
  rw [Train.imagAverage,he]
  rw [paired,ite_eq_right (by decide),append_cut,insertSide_left,insertSide_left] at hn
  exact hn

end Train
end Kpz.ThermalTransport
