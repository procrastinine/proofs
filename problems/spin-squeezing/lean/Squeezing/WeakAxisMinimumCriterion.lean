module

public import Squeezing.WeakAxisMinimumIntermediate

@[expose] public section

/-!
# Exactly when a given time sequence produces scalable squeezing

The same criterion applies to a pure-state witness and to the
optimized cost. The witness formulation needs no assumption on the
mean spin. Its nonvanishing follows from the definition of a witness.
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


variable {m : ℕ} {ρ : Op (m+2)} {s e M : ℝ}

theorem Readout.bounded (h : Readout ρ s e) (hp : magnetization ρ ≠ 0)
    (hn : 1 ≤ scale m) (he : e ≤ 1) (hs : 0 ≤ s) (hm : s ≤ M) :
    1 ≤ cost ρ*(2+(M+2*(1+M))^2) := by
  have ht : s/scale m ≤ M := (div_le_self hs hn).trans hm
  have hu : |MixedNoise.cross ρ| ≤ M+2*(1+M) := by
    apply h.cross.trans
    rw [abs_of_nonneg hs,tolerance]
    have := scale_positive m
    linear_combination hm + 2*(1+s/scale m)*he + 2*ht
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  exact (h.uncertainty hp).trans
    (mul_le_mul_of_nonneg_left (by gcongr) (h.compare.centered.cost_positive hp).le)

namespace Protocol
variable (p : Protocol n H a δ)
include p

theorem unbounded_shear (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k))
    (hc : Tendsto (fun k => cost (quench (H k) (t k))) atTop (𝓝 0)) :
    Tendsto (fun k => a k*t k/2) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hu := hc.mul_const (2+(M+2*(1+M))^2)
  rw [zero_mul] at hu
  filter_upwards [p.readout,p.coupling,hs,hu.eventually_lt_const zero_lt_one,
    (scale_top p.size).eventually (eventually_ge_atTop 1),p.error.eventually_le_const zero_lt_one]
      with k hr ha hk hv hn he
  by_contra! h
  exact hv.not_ge ((hr _ hk.1).bounded hk.2.2 hn he
    (div_nonneg (mul_nonneg ha.le hk.1) (by norm_num)) h.le)

theorem cost_iff (hs : ∀ᶠ k in atTop, admissible (H k) (a k) (t k)) :
    Tendsto (fun k => cost (quench (H k) (t k))) atTop (𝓝 0) ↔
    Tendsto (fun k => a k*t k/2) atTop atTop ∧
      Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  constructor
  · intro hc
    have hz := p.unbounded_shear hs hc
    obtain ⟨_,hb⟩ := p.bounded_shear hs (hc.eventually_le_const zero_lt_one)
    have h := comparison p.size hz p.error p.nn (p.sample (t:=t) (hs.mono fun _ hk => hk.1))
    exact ⟨hz,h.before_collapse hb hc⟩
  rintro ⟨hz,ht⟩
  have hg : Tendsto (fun k => (a k*t k/2)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hz
  have hu := (p.intermediate hz ht).2.2.1.mul (target_small ht hg)
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards [target_positive (n:=n) hg] with k hk
  exact div_mul_cancel₀ _ hk.ne'

theorem witness_iff (hs : ∀ᶠ k in atTop, 0 ≤ t k ∧ a k*t k/2 ≤ horizon (n k)) :
    (∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      squeezeWitness (Protection.schrodinger (H k) (t k) (plusX (n k+2))) (q k)) ↔
    Tendsto (fun k => a k*t k/2) atTop atTop ∧
      Tendsto (fun k => (a k*t k/2)/Real.sqrt (particles (n k))) atTop (𝓝 0) := by
  simp only [←GraphCost.witness]
  constructor
  · rintro ⟨q,hq,hw⟩
    have hh : ∀ᶠ k in atTop, Centered (quench (H k) (t k)) :=
      (p.sample (t:=t) (hs.mono fun _ hk => hk.1)).mono fun _ hk => hk.compare.centered
    have hp := (hh.and hw).mono fun _ hk =>
      ((witness_plane_general hk.1.size hk.1.y hk.1.z).mp hk.2).1
    apply (p.cost_iff (t:=t) ((hs.and hp).mono fun _ hk => ⟨hk.1.1,hk.1.2,hk.2⟩)).mp
    exact squeeze_zero' ((hh.and hp).mono fun _ hk => (hk.1.cost_positive hk.2).le)
      (hw.mono fun _ hk => Homogeneous.Direction.cost_le hk) hq
  rintro ⟨hz,ht⟩
  exact (p.intermediate hz ht).1

end Protocol

end Minimum
end Squeezing.WeakAxis
