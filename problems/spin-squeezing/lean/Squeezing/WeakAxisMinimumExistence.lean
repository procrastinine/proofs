module

public import Squeezing.WeakAxisMinimumLocalization
public import Squeezing.HomogeneousTransfer
public import Squeezing.ProductEnergyTorque

@[expose] public section

/-!
# Attainment of the first minimum

Compactness gives an actual optimizing time up to square root shear,
where the mean spin is bounded away from zero. The localization result
then gives optimality across the full window, even if the mean spin
vanishes at some later times.
-/

noncomputable section
namespace Squeezing.WeakAxis
namespace Minimum
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
  GraphCost Parity GraphSpin.Angle
open Velocity (translate translate_sub translate_smul)
open Filter
open scoped Topology InnerProductSpace

variable {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)} {a δ t z : ℕ → ℝ}
  {κ c b : ℝ}


variable {m : ℕ} {G : Op (m+2)} {α τ : ℝ}

def interval (m : ℕ) (α : ℝ) := Set.Icc 0 (2*Real.sqrt (particles m)/α)

theorem mem_interval (ha : 0 < α) :
    τ ∈ interval m α ↔ 0 ≤ τ ∧ α*τ/2 ≤ Real.sqrt (particles m) := by
  rw [interval,Set.mem_Icc,le_div_iff₀ ha,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_comm τ,mul_comm (Real.sqrt _)]

theorem continuous_cost (hs : magnetization (quench G τ) ≠ 0) :
    ContinuousAt (fun u => cost (quench G u)) τ := by
  have hc : Continuous (quench G) := by
    simpa only [Function.comp_def,Homogeneous.output_propagator] using
      (Homogeneous.output_continuous _).comp (ProductEnergy.propagator_continuous G)
  exact (Homogeneous.Direction.cost_continuous (Homogeneous.positive_of_signal hs)).comp
    hc.continuousAt

theorem Minimizer.attained (h : Minimizer G α τ) :
    squeezeWitness (Protection.schrodinger G τ (plusX (m+2))) (optimum G α) := by
  rw [←h.eq]
  exact (GraphCost.witness G τ _).mp
    (Homogeneous.Direction.attained (Homogeneous.positive_of_signal h.1.2.2))

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem signal_limit (ht : ∀ᶠ k in atTop, 0 ≤ t k)
    (hz : Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 κ)) :
    Tendsto (fun k => magnetization (quench (H k) (t k))) atTop (𝓝 (Real.exp (-κ^2/2))) := by
  have h₀ : ∀ᶠ k in atTop, 0 ≤ a k*t k/2 := by
    filter_upwards [p.coupling,ht] with k ha hk
    positivity
  have h₁ := bounded_window p.size (hz.eventually_le_const (lt_add_one κ))
  have hm := Diffusive.polarization_limit p.size hz 1
  rw [one_mul] at hm
  exact close_limit hm (error_small p.size p.error p.nn h₀ h₁)
    ((p.sample ht).mono fun _ hk => hk.contrast)

theorem interval_admissible :
    ∀ᶠ k in atTop, ∀ τ ∈ interval (n k) (a k), admissible (H k) (a k) τ := by
  apply GraphCost.uniform
  intro φ hφ u hu
  have hp := p.comp hφ
  have hb : ∀ᶠ k in atTop, |a (φ k)*u k/2/Real.sqrt (particles (n (φ k)))| ≤ 1 := by
    filter_upwards [hφ.eventually p.coupling] with k ha
    obtain ⟨ht,hs⟩ := (mem_interval ha).mp (hu k)
    rw [abs_of_nonneg (by positivity),div_le_one (Real.sqrt_pos.mpr (size_pos _))]
    exact hs
  apply compactness hb
  intro ψ hψ x hx
  have ht := Eventually.of_forall (f:=atTop) fun k => (hu (ψ k)).1
  have hm := (hp.comp hψ).signal_limit (t:=u ∘ ψ) ht hx
  have hz := bounded_window (n:=n ∘ φ ∘ ψ)
    (z:=fun k => a (φ (ψ k))*u (ψ k)/2) (p.size.comp (hφ.comp hψ))
    (hx.eventually_le_const (lt_add_one _))
  filter_upwards [hm.eventually_const_lt (Real.exp_pos _),hz] with k hk hs
  exact ⟨(hu _).1,hs,hk.ne'⟩

theorem time_mem (hx : 0 < κ) :
    ∀ᶠ k in atTop, time (n k) (a k) κ ∈ interval (n k) (a k) := by
  have hz := cubic_early (s:=fun k => a k*time (n k) (a k) κ/2) (x:=κ) p.size
    (tendsto_const_nhds.congr' (p.coupling.mono fun k hk => (time_scale (n k) hk κ).symm))
  filter_upwards [p.coupling,hz.eventually_le_const zero_lt_one] with k ha hk
  have := scale_positive (n k)
  exact (mem_interval ha).mpr ⟨by unfold time; positivity,
    (div_le_one (Real.sqrt_pos.mpr (size_pos _))).mp hk⟩

theorem exists_minimizer :
    ∀ᶠ k in atTop, ∃ τ, Minimizer (H k) (a k) τ := by
  filter_upwards [p.coupling,p.interval_admissible,p.uniform_containment,
    p.time_mem (Optimal.angle_pos zero_lt_one),p.at_optimum.eventually_le_const value_lt_two]
      with k ha hs hl ht hv
  have hc : ContinuousOn (fun u => cost (quench (H k) u)) (interval (n k) (a k)) :=
    fun u hu => (continuous_cost (hs u hu).2.2).continuousWithinAt
  obtain ⟨τ,hτ,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity)) hc
  refine ⟨τ,hs τ hτ,?_⟩
  intro u hu
  by_contra! hf
  have hw := (mul_le_mul_of_nonneg_left (hf.le.trans (hm ht)) (sq_nonneg _)).trans hv
  exact hf.not_ge (hm ((mem_interval ha).mpr ⟨hu.1,hl u ⟨hu,hw⟩⟩))

end Protocol

end Minimum
end Squeezing.WeakAxis
