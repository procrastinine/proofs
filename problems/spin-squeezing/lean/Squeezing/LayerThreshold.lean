module

public import Squeezing.LayerClock

@[expose] public section

/-!
# The exact hidden-size threshold

For an arbitrary sequence of layer sizes, rotational interactions, and
hidden diagonal potentials, the coupled model admits a vanishing
measured cost at some sequence of times if and only if $M/N\to0$.
The constructive implication uses a cubic-time clock and a single
perpendicular readout with macroscopic mean spin.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed OAT CubicTime Filter
open scoped Topology

def sizeRatio (n M : ℕ) := (M:ℝ)/particles n

theorem loss_bound (n M : ℕ) : loss n M ≤ 2*sizeRatio n M := by
  rw [loss,sizeRatio,particles,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) M]

theorem ratio_bound {n M : ℕ} (h : loss n M ≤ 1/2) : sizeRatio n M ≤ 2*loss n M := by
  rw [loss,div_le_iff₀ (by positivity)] at h
  rw [loss,sizeRatio,particles,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (2*(M:ℝ))*h + 2*Nat.cast_nonneg (α:=ℝ) M

theorem clock_ratio (n M : ℕ) {b : ℝ} (hb : 0 < b) (τ : ℝ) :
    badTime b τ n M / scale n = τ/b/(1+sizeRatio n M)^(2/3:ℝ) := by
  have hn := size_pos n
  have hm := size_pos (n+M)
  have hs := scale_positive n
  have he : 1+sizeRatio n M = particles (n+M)/particles n := by
    rw [sizeRatio,show particles (n+M) = particles n + M by unfold particles; push_cast; ring]
    field_simp
  rw [badTime,twistAngle,he,Real.div_rpow hm.le hn.le,←scale_square n]
  have ht := Real.rpow_pos_of_pos hm (2/3:ℝ)
  rw [←scale_cube n]
  field_simp

def clockCost (n M : ℕ) (τ : ℝ) := loss n M / fullMean (n+M) τ ^ 2 +
  retained n M * (2*coefficient 1 τ/particles (n+M)^(2/3:ℝ))

variable {n M : ℕ → ℕ} {b τ : ℝ} {K : (k : ℕ) → Op (n k+2)}

theorem total_grows (hn : Tendsto n atTop atTop) (M : ℕ → ℕ) :
    Tendsto (fun k => n k+M k) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hn

theorem loss_iff :
    Tendsto (fun k => loss (n k) (M k)) atTop (𝓝 0) ↔
    Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 0) := by
  constructor
  · intro h
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards with k
      unfold sizeRatio particles
      positivity
    exact (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ hk => ratio_bound hk
  · intro h
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => loss_nonnegative _ _) (fun _ => loss_bound _ _)

theorem retained_limit {c : ℝ} (h : Tendsto (fun k => loss (n k) (M k)) atTop (𝓝 c)) :
    Tendsto (fun k => retained (n k) (M k)) atTop (𝓝 (1-c)) := by
  apply (h.const_sub 1).congr'
  filter_upwards with k
  linarith only [weights (n k) (M k)]

theorem clock_limit (hb : 0 < b) (τ : ℝ)
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 0)) :
    Tendsto (fun k => badTime b τ (n k) (M k) / scale (n k)) atTop (𝓝 (τ/b)) := by
  have ht := (h.const_add 1).rpow_const (p:=(2/3:ℝ)) (Or.inl (by norm_num))
  rw [add_zero,Real.one_rpow] at ht
  have hu := (tendsto_const_nhds (x:=τ/b)).div ht one_ne_zero
  rw [div_one] at hu
  apply hu.congr'
  filter_upwards with k
  exact (clock_ratio _ _ hb _).symm

theorem clock_cost_vanishes (hn : Tendsto n atTop atTop) (τ : ℝ)
    (h : Tendsto (fun k => sizeRatio (n k) (M k)) atTop (𝓝 0)) :
    Tendsto (fun k => clockCost (n k) (M k) τ) atTop (𝓝 0) := by
  have hL := loss_iff.mpr h
  have ht := total_grows hn M
  have hp := (fullMean_limit τ).comp ht
  have hh := ((MixedNoise.inverse_square.comp ht).const_mul (2*coefficient 1 τ))
  have hu := (hL.div (hp.pow 2) (by norm_num)).add ((retained_limit hL).mul hh)
  rw [zero_div,mul_zero,mul_zero,zero_add] at hu
  apply hu.congr'
  filter_upwards with k
  simp only [Function.comp_apply,clockCost,scale_square,Pi.div_apply,mul_one_div]

theorem clock_readout (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (hτ : 0 < τ) (V : (k : ℕ) → Config (M k) → ℝ) :
    ∀ᶠ k in atTop,
      let ρ := reduced (M k) (bad (K k) (M k) b + hidden (V k)) (badTime b τ (n k) (M k))
      particles (n k)/4 ≤ mean ρ (jx (n k+2)) ∧ Witness ρ (clockCost (n k) (M k) τ) := by
  have ht := total_grows hn M
  filter_upwards [ht.eventually (scalable zero_lt_one le_rfl hτ),
    ((fullMean_limit τ).comp ht).eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2<1))]
    with k hk hp
  have h₁ : 1/2 < fullMean (n k+M k) τ := hp
  dsimp only
  constructor
  · rw [bad_mean (hK k) hb]
    linarith only [mul_le_mul_of_nonneg_left h₁.le (size_pos (n k)).le]
  · rw [bad_clock (hK k) hb]
    exact observe zero_le_one le_rfl ((by norm_num : (0:ℝ)<1/2).trans h₁) hk.2.1

theorem scalable_iff (hn : Tendsto n atTop atTop) (hK : ∀ k, Rotational (K k))
    (hb : 0 < b) (V : (k : ℕ) → Config (M k) → ℝ) :
    (∃ t q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      Witness (reduced (M k) (bad (K k) (M k) b + hidden (V k)) (t k)) (q k)) ↔
      Tendsto (fun k => (M k:ℝ)/particles (n k)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨t,q,hq,hw⟩
    apply loss_iff.mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
    · exact Eventually.of_forall fun _ => loss_nonnegative _ _
    exact hw.mono fun k hk => all_time (hK k) _ _ hk
  · intro h
    refine ⟨fun k => badTime b 1 (n k) (M k),_,clock_cost_vanishes hn 1 h,?_⟩
    exact (clock_readout hn hK hb zero_lt_one V).mono fun _ hk => hk.2

end Squeezing.Layer
