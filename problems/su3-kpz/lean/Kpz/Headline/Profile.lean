import Kpz.Headline.Scaling
import Kpz.Headline.Main
import Kpz.Profile.SharpPhysical

/-! Power-rate scaling of the infinite-volume limit of the open-chain traces. -/

noncomputable section
open Real Matrix Filter
open scoped Topology

namespace Kpz.Headline
open Kpz.LaxFamily Kpz.Profile Kpz.Setting

/-- For each dimension all normalized traces have the same limiting
two-point function and the same asymptotic moment coefficients. -/
theorem swap_chain_profile : CommonScaling := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨n,T,hT⟩ := exists_isSuBasis d
  have hn := hT.card_eq hd
  let a : Fin n := ⟨0,by nlinarith [Nat.sub_add_cancel (show 1 ≤ d^2 by nlinarith)]⟩
  have h0 : T a ≠ 0 := by
    intro he
    have ha := hT.trace_mul a a
    norm_num [he] at ha
  have hH := hT.herm a
  have ht := hT.trace_eq_zero a
  obtain ⟨G,h,_⟩ := exchange_limit hd hH h0 ht
  refine ⟨ct (T a),G,?_,h.continuous,h.even hd hH h0 ht,h.zero_pos hd hH h0 ht,
    h.response_bounds hd hH h0 ht,h.response_rate hd hH h0 ht,h.clockMoment_rate hd hH h0 ht,?_⟩
  · intro q hq hq₀ hq' t x
    rw [Kpz.Main.charge_independence hd hH h0 ht hq hq₀ hq' t x]
    simp only [correlation_eq]
    exact Kpz.Experiment.tendsto_trace_swap_chain hq t x
  · intro ℓ hl hu
    exact ⟨h.momentCoefficient_pos hd hH h0 ht hl hu,h.moment_rate hd hH h0 ht hl hu⟩

end Kpz.Headline
