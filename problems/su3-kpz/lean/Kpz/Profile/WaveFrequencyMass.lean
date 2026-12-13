import Kpz.Profile.WaveFrequencyCurrent
import Kpz.Profile.WaveFrequencyTail

/-!
# Passing the current interval asymptotic to the frequency law

For each radius r, take the current window of radius r times the
three-halves power of the momentum. After the Ward correction its
power error becomes a negative power of r. The truncated second
moments of the weak limit enjoy this error at every radius above one,
which in turn gives a quantitative probability tail.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

variable {A C η k r : ℝ}

lemma scaled_rapidity {r k : ℝ} (hr : 1 < r) (hk : k ≠ 0) (η : ℝ) :
    let v := r*|k|^(3/2:ℝ)
    |k| ≤ v^(2/3:ℝ) ∧ (|k|/v^(2/3:ℝ))^η = r^(-((2/3)*η)) := by
  intro v
  have hr' := zero_lt_one.trans hr
  have hk' := abs_pos.mpr hk
  have he : v^(2/3:ℝ) = r^(2/3:ℝ)*|k| := by
    unfold v
    rw [Real.mul_rpow hr'.le (by positivity),scale_pow]
  rw [he]
  refine ⟨le_mul_of_one_le_left hk'.le (Real.one_le_rpow hr.le (by norm_num)),?_⟩
  have he' : |k|/(r^(2/3:ℝ)*|k|) = (r^(2/3:ℝ))⁻¹ := by field_simp
  rw [he',Real.rpow_neg hr'.le,Real.rpow_mul hr'.le,
    Real.inv_rpow (by positivity)]

lemma small_window (r : ℝ) :
    Tendsto (fun k => r*|k|^(3/2:ℝ)) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun k : ℝ => r*|k|^(3/2:ℝ)) :=
    continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num)))
  simpa [Real.zero_rpow (show (3/2:ℝ) ≠ 0 by norm_num)] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))

def intervalEstimate (q : Matrix (Fin d) (Fin d) ℂ) (A C η : ℝ) : Prop :=
  ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ v^(2/3:ℝ) →
    |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - A| ≤ C * (v^η + (|k| / v^(2/3:ℝ))^η)

theorem limit_second (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hν : Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 ν))
    (hη : 0 < η) (h : intervalEstimate q A C η) {R : ℝ} (hR : 1 < R) :
    R^(2/3:ℝ)*(A-C*R^(-((2/3)*η))) ≤ second ν R ∧
    second ν R ≤ R^(2/3:ℝ)*(A+C*R^(-((2/3)*η))) := by
  have hR' := zero_lt_one.trans hR
  have hp (a : ℝ) : ContinuousAt (fun y => y^a) R :=
    continuousAt_id.rpow_const (Or.inl hR'.ne')
  refine second_limit (L := fun y => y^(2/3:ℝ)*(A-C*y^(-((2/3)*η))))
    (U := fun y => y^(2/3:ℝ)*(A+C*y^(-((2/3)*η)))) hν hR
    ((hp _).mul (continuousAt_const.sub (continuousAt_const.mul (hp _))))
    ((hp _).mul (continuousAt_const.add (continuousAt_const.mul (hp _)))) ?_
  intro r hr
  have hr' := zero_lt_one.trans hr
  let v := fun k : ℝ => r*|k|^(3/2:ℝ)
  let b := fun k : ℝ => C*((v k)^η+r^(-((2/3)*η)))
  let w := fun k : ℝ => (Dk k^2/|k|^2)*r^(2/3:ℝ)
  have hv : Tendsto (fun k => (v k)^η) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hη.ne'] using (small_window r).rpow_const (Or.inr hη.le)
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 (C*r^(-((2/3)*η)))) := by
    simpa only [zero_add] using (hv.add_const (r^(-((2/3)*η)))).const_mul C
  have hw : Tendsto w (𝓝[≠] 0) (𝓝 (r^(2/3:ℝ))) := by
    simpa only [one_mul] using ratio_limit.mul_const (r^(2/3:ℝ))
  refine ⟨fun k => w k*(A-b k),fun k => w k*(A+b k),
    hw.mul (tendsto_const_nhds.sub hb),hw.mul (tendsto_const_nhds.add hb),?_⟩
  filter_upwards [self_mem_nhdsWithin,(small_window r).eventually (ge_mem_nhds zero_lt_one)] with k hk hk'
  have hk₀ : k ≠ 0 := hk
  obtain ⟨he,he'⟩ := scaled_rapidity hr hk₀ η
  have h₀ : 0 < v k := by have := abs_pos.mpr hk₀; unfold v; positivity
  have h₁ := h k (v k) h₀ hk' he
  change (|k|/(v k)^(2/3:ℝ))^η = _ at he'
  rw [he',abs_le] at h₁
  have hw₀ : 0 ≤ w k := by unfold w; positivity
  rw [current_moment hH h0 ht hk₀ hr']
  change w k * (A-b k) ≤ w k * _ ∧ w k * _ ≤ w k * (A+b k)
  unfold b
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [h₁.1]) hw₀,
    mul_le_mul_of_nonneg_left (by linarith only [h₁.2]) hw₀⟩

theorem tail_of_interval (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hν : Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 ν))
    (hC : 0 ≤ C) (hη : 0 < η) (h : intervalEstimate q A C η)
    {R : ℝ} (hR : 1 < R) :
    |R^(4/3:ℝ)*tail ν R - A/2| ≤ (5/2)*C*R^(-((2/3)*η)) :=
  tail_power hC (by positivity : 0 < (2/3)*η)
    (fun _ => limit_second hH h0 ht hν hη h) hR

end Frequency
end Kpz.Profile
