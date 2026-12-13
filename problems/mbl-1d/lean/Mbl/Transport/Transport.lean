module

public import Mbl.Transport.Response

/-!
# Closed-chain transport from a bound on the integrated current

For a density profile, W denotes the squared Euclidean norm of its
gradient. The motion estimate may be given after disorder averaging.
All coefficients in the spectral bounds are numerical multiples of
the same constant C. Hence the estimates are uniform in the chain
and apply also when a volume limit is taken first.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace Mbl.Transport

def SmallFlow (μ : Measure ℝ) (C δ W : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → flow μ t ≤ C * (1+t)^(2*δ) * W

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C δ W η v : ℝ}

namespace SmallFlow

omit [IsFiniteMeasure μ] in
lemma nonneg (h : SmallFlow μ C δ W) : 0 ≤ C*W := by
  simpa using (flow_nonneg μ 0).trans (h 0 le_rfl)

omit [IsFiniteMeasure μ] in
lemma window (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc 0 η⁻¹) :
    flow μ t ≤ 2*C*η^(-(2*δ))*W := by
  have hh : (1+t)^(2*δ) ≤ 2*η^(-(2*δ)) := by
    have he : 1+t ≤ 2*η⁻¹ := by linarith [ht.2, (one_le_inv₀ hη).mpr hη']
    refine (rpow_le_rpow (by linarith [ht.1]) he (by positivity : 0 ≤ 2*δ)).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (inv_pos.mpr hη).le, inv_rpow hη.le, rpow_neg hη.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hδ').trans_eq (rpow_one _)
  apply (h t ht.1).trans
  convert mul_le_mul_of_nonneg_left hh h.nonneg using 1 <;> ring

theorem laplace (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) :
    response μ η ≤ 4*C*η^(1-2*δ)*W := by
  refine (response_of_flow hη (h.window hδ hδ' hη hη')).trans_eq ?_
  rw [sub_eq_add_neg, rpow_add hη, rpow_one]
  ring

theorem current (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) :
    currentMass μ v ≤ 8*C*v^(2-2*δ)*W := by
  refine (currentMass_le μ hv).trans ((mul_le_mul_of_nonneg_left
    (h.laplace hδ hδ' hv hv') (by positivity : 0 ≤ 2*v)).trans_eq ?_)
  rw [show 2-2*δ = 1 + (1-2*δ) by ring, rpow_add hv, rpow_one]
  ring

theorem wave (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) :
    waveMass μ v ≤ 8*C*v^(-(2*δ))*W := by
  apply le_of_mul_le_mul_left _ hv
  refine (waveMass_le μ hv).trans ((mul_le_mul_of_nonneg_left
    (h.laplace hδ hδ' hv hv') (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [sub_eq_add_neg, rpow_add hv, rpow_one]
  ring

theorem transport (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : δ < 1/2)
    (hv : 0 < v) (hv' : v ≤ 1) :
    response μ v ≤ 4*C*v^(1-2*δ)*W ∧ currentMass μ v ≤ 8*C*v^(2-2*δ)*W ∧
      waveMass μ v ≤ 8*C*v^(-(2*δ))*W := by
  have hd : 2*δ ≤ 1 := by linarith
  exact ⟨h.laplace hδ hd hv hv', h.current hδ hd hv hv', h.wave hδ hd hv hv'⟩

end SmallFlow

lemma response_majorant (C W : ℝ) (hδ : δ < 1/2) :
    Tendsto (fun η : ℝ => 4*C*η^(1-2*δ)*W) (𝓝[>] 0) (𝓝 0) := by
  have hh : 0 < 1-2*δ := by linarith
  have ht := ((continuous_rpow_const hh.le).continuousAt (x := (0:ℝ))).tendsto
  simpa only [zero_rpow hh.ne', mul_zero, zero_mul] using
    tendsto_nhdsWithin_of_tendsto_nhds ((ht.const_mul (4*C)).mul_const W) (s := Set.Ioi 0)

theorem SmallFlow.zero_frequency (h : SmallFlow μ C δ W) (hδ : 0 ≤ δ) (hδ' : δ < 1/2) :
    Tendsto (response μ) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (response_majorant C W hδ')
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    exact response_nonneg μ hη.1.le
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
  exact (h.transport hδ hδ' hη.1 hη.2).1

section Volumes

variable {ι : Type*} {ν : ι → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)] {w : ι → ℝ}
    (h : ∀ i, SmallFlow (ν i) C δ (w i)) (hC : 0 ≤ C) (hw : ∀ i, w i ≤ W)
    (hδ : 0 ≤ δ) (hδ' : δ < 1/2)

include h hC hw hδ hδ'

lemma uniform_response_bound (hη : 0 < η) (hη' : η ≤ 1) (i : ι) :
    response (ν i) η ≤ 4*C*η^(1-2*δ)*W :=
  ((h i).transport hδ hδ' hη hη').1.trans (mul_le_mul_of_nonneg_left (hw i) (by positivity))

/-- The choice of volume and normalized profile may vary with η. -/
theorem uniform_zero_frequency :
    TendstoUniformly (fun η i => response (ν i) η) (fun _ => 0) (𝓝[>] 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ),
    (response_majorant C W hδ').eventually_lt_const hε] with η hη he
  intro i
  rw [dist_zero_left, Real.norm_of_nonneg (response_nonneg _ hη.1.le)]
  exact (uniform_response_bound h hC hw hδ hδ' hη.1 hη.2 i).trans_lt he

/-- If a thermodynamic response exists at each positive regulator,
the same power controls it and the zero-frequency limit vanishes. -/
theorem volume_first {l : Filter ι} [l.NeBot] {R : ℝ → ℝ}
    (hR : ∀ η : ℝ, 0 < η → η ≤ 1 → Tendsto (fun i => response (ν i) η) l (𝓝 (R η))) :
    (∀ η : ℝ, 0 < η → η ≤ 1 → 0 ≤ R η ∧ R η ≤ 4*C*η^(1-2*δ)*W) ∧
      Tendsto R (𝓝[>] 0) (𝓝 0) := by
  have hb (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
      0 ≤ R η ∧ R η ≤ 4*C*η^(1-2*δ)*W :=
    ⟨ge_of_tendsto (hR _ hη hη') (Eventually.of_forall (fun i => response_nonneg _ hη.le)),
     le_of_tendsto (hR _ hη hη') (Eventually.of_forall
       (uniform_response_bound h hC hw hδ hδ' hη hη'))⟩
  refine ⟨hb, squeeze_zero' ?_ ?_ (response_majorant C W hδ')⟩
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
    exact (hb η hη.1 hη.2).1
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
  exact (hb η hη.1 hη.2).2

end Volumes

end Mbl.Transport
