module

public import Squeezing.MixedNoisePenalty

@[expose] public section

/-!
# Exact criterion for retaining scalable squeezing

For arbitrary input states obeying the axial constraints a vanishing
cost survives Gaussian averaging exactly when the noise penalty tends
to zero. With a nonvanishing macroscopic contrast this reduces to
$Nd/(1+B^2)\to0$. The time dependence of the input states may be
arbitrary.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Mixed Filter
open scoped NNReal Topology

variable {N : ℕ → ℕ} {ρ : (n : ℕ) → Op (N n)} {d : ℕ → ℝ≥0}

/-- Each spin density is measured in a single perpendicular direction.
A vanishing mean rules out a witness even if the infimum is empty. -/
def Vanishing (ρ : (n : ℕ) → Op (N n)) : Prop :=
  ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Witness (ρ n) (q n)

theorem vanishing_iff (h : ∀ᶠ n in atTop, Centered (ρ n)) :
    Vanishing ρ ↔ (∀ᶠ n in atTop, magnetization (ρ n) ≠ 0) ∧
      Tendsto (fun n => trialCost (ρ n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨q,hq,hw⟩
    refine ⟨(h.and hw).mono fun _ hn => (hn.1.plane.mp hn.2).1,?_⟩
    have ht := hq.const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact h.mono fun _ hn => hn.trial_nonnegative
    filter_upwards [h,hw,hq.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with _ hn hw' hq'
    exact hn.near_trial hw' hq'
  · rintro ⟨hp,ht⟩
    exact ⟨_,ht,(h.and hp).mono fun _ hn => hn.1.trial hn.2⟩

theorem Vanishing.pullback (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hw : Vanishing (fun n => common (d n) (ρ n))) : Vanishing ρ := by
  obtain ⟨q,hq,hw⟩ := hw
  exact ⟨q,hq,(h.and hw).mono fun _ hn => hn.1.pullback _ hn.2⟩

theorem variance_vanishes (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hr : Tendsto (fun n => relativeVariance (ρ n) (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => (d n:ℝ)) atTop (𝓝 0) := by
  have ht := hr.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => NNReal.coe_nonneg _
  exact h.mono fun _ hn => hn.variance_bound _

theorem relative_vanishes (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hp : ∀ᶠ n in atTop, magnetization (ρ n) ≠ 0)
    (ht : Tendsto (fun n => penalty (ρ n) (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => relativeVariance (ρ n) (d n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    change 0 ≤ relativeVariance _ _
    unfold relativeVariance
    positivity
  exact (h.and hp).mono fun _ hn => hn.1.penalty_lower hn.2 _

theorem penalty_iff (h : ∀ᶠ n in atTop, Centered (ρ n)) {ε : ℝ} (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, ε ≤ magnetization (ρ n)^2) :
    Tendsto (fun n => penalty (ρ n) (d n)) atTop (𝓝 0) ↔
      Tendsto (fun n => relativeVariance (ρ n) (d n)) atTop (𝓝 0) := by
  constructor
  · exact relative_vanishes h (hp.mono fun _ hn => sq_pos_iff.mp (he.trans_le hn))
  · intro hr
    have hd := variance_vanishes h hr
    have ht := (hr.mul ((hd.div_const 2).const_add 1)).div_const ε
    rw [zero_mul,zero_div] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact h.mono fun _ hn => hn.penalty_nonnegative _
    exact (h.and hp).mono fun _ hn => hn.1.penalty_upper he hn.2 _

theorem gaussian_iff (h : ∀ᶠ n in atTop, Centered (ρ n)) (d : ℕ → ℝ≥0) :
    Vanishing (fun n => common (d n) (ρ n)) ↔
      Vanishing ρ ∧ Tendsto (fun n => penalty (ρ n) (d n)) atTop (𝓝 0) := by
  have hr : ∀ᶠ n in atTop, Centered (common (d n) (ρ n)) :=
    h.mono fun _ hn => hn.rotate _
  constructor
  · intro hw
    have hv := hw.pullback h
    have hp := ((vanishing_iff h).mp hv).1
    have ht := ((vanishing_iff hr).mp hw).2
    refine ⟨hv,?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact h.mono fun _ hn => hn.penalty_nonnegative _
    filter_upwards [h,hp] with n hn hp'
    exact (le_add_of_nonneg_left hn.trial_nonnegative).trans (hn.trial_comparison hp' _).1
  · rintro ⟨hw,ht⟩
    obtain ⟨hp,hj⟩ := (vanishing_iff h).mp hw
    apply (vanishing_iff hr).mpr
    refine ⟨(h.and hp).mono fun _ hn => hn.1.polarized _ hn.2,?_⟩
    have hd := variance_vanishes h (relative_vanishes h hp ht)
    have hu := (hd.const_mul 2).rexp.mul (hj.add ht)
    rw [add_zero,mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact hr.mono fun _ hn => hn.trial_nonnegative
    exact (h.and hp).mono fun _ hn => (hn.1.trial_comparison hn.2 _).2

theorem macroscopic_iff (h : ∀ᶠ n in atTop, Centered (ρ n)) {ε : ℝ} (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, ε ≤ magnetization (ρ n)^2) (d : ℕ → ℝ≥0) :
    Vanishing (fun n => common (d n) (ρ n)) ↔ Vanishing ρ ∧
      Tendsto (fun n => (N n:ℝ)*(d n:ℝ)/(1+cross (ρ n)^2)) atTop (𝓝 0) := by
  rw [gaussian_iff h,penalty_iff h he hp]
  rfl

end Squeezing.MixedNoise
