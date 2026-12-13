module

public import Squeezing.RadiusStatic
public import Squeezing.RadiusCrossing
public import Squeezing.RadiusLaw

@[expose] public section

/-!
# Squeezing and Gibbs order at the same microscopic energy
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphEnergy.Thermal Mixed MixedNoise HybridGibbs Filter
open scoped Topology

variable {n : ℕ → ℕ} {P R : ∀ i, Mat (n i)} {δ t C : ℕ → ℝ}

/-- The Gibbs state reproduces the initial energy exactly at the
unique positive inverse temperature, which can depend on volume. -/
def Matched {n : ℕ → ℕ} (Q : ∀ i, Op (n i)) (β : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, 0 < β i ∧ gibbs (Q i) (Q i) (β i) = expval (Q i) (plusX (n i)) ∧
    ∀ b, 0 < b → gibbs (Q i) (Q i) b = expval (Q i) (plusX (n i)) → b = β i

def Saturated {n : ℕ → ℕ} (Q : ∀ i, Op (n i)) (β : ℕ → ℝ) : Prop :=
  Tendsto (fun i => gibbs (Q i) (planar (n i)) (β i)/(n i:ℝ)^2) atTop (𝓝 (1/4)) ∧
  Tendsto (fun i => gibbs (Q i) ((jz (n i))^2) (β i)/(n i:ℝ)^2) atTop (𝓝 0)

/-- Cost of comparing uniform exchange to overlap exchange. -/
structure Comparison {n : ℕ → ℕ} (P : ∀ i, Mat (n i)) (δ C : ℕ → ℝ) : Prop where
  bound : ∀ᶠ i in atTop, 0 ≤ C i ∧ ∀ v : Space (n i),
    expval (deficit (n i)) v ≤ C i * singletCost (profile (P i) 1) v
  small : Tendsto (fun i => C i * δ i) atTop (𝓝 0)

namespace Run
variable (h : Run P R δ t Δ K)
include h

theorem small_weight : Tendsto δ atTop (𝓝 0) := by
  apply squeeze_zero' (h.rows.mono fun i ha => ha.positive) _ h.small
  filter_upwards [h.rows] with i ha
  calc
    δ i ≤ ((n i:ℝ)*δ i)*δ i := le_mul_of_one_le_left ha.positive ha.scale
    _ = (n i:ℝ)*δ i^2 := by ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

theorem matched : ∃ β, Matched (fun i => H (profile (P i) (R i)) Δ) β := by
  classical
  let p (i : ℕ) (b : ℝ) := 0 < b ∧ gibbs (H (profile (P i) (R i)) Δ)
    (H (profile (P i) (R i)) Δ) b = expval (H (profile (P i) (R i)) Δ) (plusX (n i))
  refine ⟨fun i => if hi : ∃ b, p i b then hi.choose else 0, ?_⟩
  filter_upwards [h.rows,h.mixing,h.small_weight.eventually (gt_mem_nhds one_pos),
    h.growing.eventually (eventually_gt_atTop 0)] with i ha hb hd hn
  have hu : ∃! b, p i b := match_energy ha hb hd hn
  have he := hu.exists
  rw [dite_eq_left he]
  exact ⟨he.choose_spec.1,he.choose_spec.2,fun b h1 h2 => hu.unique ⟨h1,h2⟩ he.choose_spec⟩

theorem small_static (hc : Comparison P δ C) :
    Tendsto (fun i => (2*C i+2*K)*(4*K*δ i)) atTop (𝓝 0) := by
  have hh := (hc.small.const_mul (8*K)).add (h.small_weight.const_mul (8*K^2))
  rw [mul_zero,mul_zero,add_zero] at hh
  exact hh.congr fun _ => by ring

theorem saturation (hc : Comparison P δ C) {β : ℕ → ℝ}
    (hm : Matched (fun i => H (profile (P i) (R i)) Δ) β) :
    Saturated (fun i => H (profile (P i) (R i)) Δ) β := by
  have he := h.small_static hc
  have hn : Tendsto (fun i => (n i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.growing
  have hh := ((hn.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop 1).add he
  rw [add_zero] at hh
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [h.rows,h.mixing,h.growing.eventually (eventually_gt_atTop 0),hc.bound,hm]
      with i ha hb hn' hi hu
    rw [Real.norm_eq_abs,←Velocity.Pointer.base_mean (H_symm _ _)]
    exact (static ha hb hn' hi.1 hi.2 (gibbs_density (H_symm _ _) _)
      ((Velocity.Pointer.base_mean (H_symm _ _) _ _).trans hu.2.1).le).1
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ he
  · rw [←Velocity.Pointer.base_mean (H_symm _ _)]
    exact div_nonneg (gibbs_density (H_symm _ _) _).axial_nonneg (sq_nonneg _)
  filter_upwards [h.rows,h.mixing,h.growing.eventually (eventually_gt_atTop 0),hc.bound,hm]
    with i ha hb hn' hi hu
  rw [←Velocity.Pointer.base_mean (H_symm _ _)]
  exact (static ha hb hn' hi.1 hi.2 (gibbs_density (H_symm _ _) _)
    ((Velocity.Pointer.base_mean (H_symm _ _) _ _).trans hu.2.1).le).2

end Run

end Squeezing.Radius
