import Kpz.ThermalRegister.TestSite

/-!
# Lower spreading from the two-site test

The response estimate descends through a change of generator scale.
A nonzero coefficient gives superdiffusive growth at arbitrarily
late times, with an upper bound on the wait for the next such time.
This conclusion uses no upper estimate on the current spectrum.
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.ThermalTransport
open Kpz.Setting Kpz.ThermalState Filter

namespace Kpz.ThermalTransport.GibbsLimit.PhysicalResponses

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {g : GibbsLimit η β} {q : One d}

theorem unscale {L z : ℂ} (hz : z ≠ 0)
    (h : g.PhysicalResponses q (z * L)) : g.PhysicalResponses q L := by
  obtain ⟨c,D,hc,hD,hΛ⟩ := h
  refine ⟨c*‖z‖,D,mul_pos hc (norm_pos_iff.mpr hz),hD,?_⟩
  filter_upwards [hΛ] with Λ h
  obtain ⟨B,r,hB,hr,s₀,R,hk⟩ := h
  refine ⟨B,r,hB,hr,s₀,R,?_⟩
  filter_upwards [hk] with k h
  intro s hs hks
  obtain ⟨hb,ht,⟨A⟩⟩ := h s hs hks
  refine ⟨hb,ht,⟨{ A with v := A.v*z, weight := ?_, local_response := ?_ }⟩⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right A.weight (norm_nonneg _)
  rw [mul_assoc]
  exact A.local_response

end Kpz.ThermalTransport.GibbsLimit.PhysicalResponses

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {k : Two d} {y v : Fin N → ℝ} {σ : ℝ}

theorem estimates (hd : 2 ≤ d) (he : η.h = toCfg k)
    (hi : Invariant V k) (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y))
    (hv : V.act v ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical η β).PhysicalResponses (V.act v) (weight η (V.act v) σ β) ∧
    ((GibbsLimit.canonical η β).PhysicalPackets (V.act v) ∨
      ∃ (t : ℝ) (hp : 0 < t), let W := Rescale.representation V hp.ne'
      ShortSite W ∧ QuadraticSite W ∧ Nonempty (RationalSquare W)) := by
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  obtain ⟨t,hp,h⟩ := rows_of_test hd hh hi hy hσ ht
  have ht' := Rescale.test hp.ne' ht
  rw [← Rescale.observable hp.ne' V y] at ht'
  have hv' : (Rescale.representation V hp.ne').act (t⁻¹ • v) ≠ 0 :=
    (Rescale.observable hp.ne' V v).trans_ne hv
  obtain ⟨hr,hu⟩ := normalized_estimates hd hh he (Rescale.invariant hp.ne' hi)
    (smul_ne_zero (inv_ne_zero hp.ne') hy) (mul_ne_zero (pow_ne_zero 2 hp.ne') hσ) ht' h hv' β
  rw [Rescale.observable] at hr hu
  have hw : (weight η (V.act v) (t^2*σ) β : ℂ) =
      ((t^2:ℝ):ℂ) * weight η (V.act v) σ β := by
    rw [Kpz.ThermalCurrent.weight,Kpz.ThermalCurrent.weight,mul_assoc,Complex.ofReal_mul]
  rw [hw] at hr
  exact ⟨hr.unscale (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hp.ne')),
    hu.imp_right (fun h => ⟨t,hp,h⟩)⟩

end Kpz.Yangian.RootConstruction

namespace Kpz.ThermalCurrent.Passes

variable {d : ℕ} [NeZero d] {η : Bond d} {q : One d} {σ : ℝ}
    (h : Passes η q σ)

include h

/-- The lower scattering estimate for every local test, in the
original spin and coupling normalization. -/
theorem responses (β : ℝ) :
    (GibbsLimit.canonical η β).PhysicalResponses q (weight η q σ β) := by
  obtain ⟨hs,hn,_,_,V,_,v,he,hi,rfl,ht⟩ := h
  have hv : v ≠ 0 := fun e => hn (by rw [e,V.act_zero])
  have hd := Kpz.Experiment.two_le_of_traceless hn (V.trace_act v)
  exact (RootConstruction.estimates hd he hi hv hs ht hn β).1

/-- In every direction obeying the nonzero test and at every finite
temperature the second spatial moment reaches order t^(4/3) in
each sufficiently large time window [T,bT³]. -/
theorem spreading (β : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ t : ℝ, T ≤ t ∧ t ≤ b*T^3 ∧ a*t^((4:ℝ)/3) ≤ physicalMoment η β q 2 t :=
  h.recurrent β (h.responses β)

/-- The upper estimate suffices for the full transport law. -/
theorem transport_of_packets {β : ℝ}
    (hu : (GibbsLimit.canonical η β).PhysicalPackets q) :
    ThreeHalves η q β :=
  h.transport hu (h.responses β)

end Kpz.ThermalCurrent.Passes

