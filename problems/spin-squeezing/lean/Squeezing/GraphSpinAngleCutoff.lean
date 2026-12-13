module

public import Squeezing.GraphSpinAngleRestore

@[expose] public section

/-!
# Choosing a common high-spin interval for all the graphs
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture GraphEnergy
  GraphDynamics Mixed Velocity GraphCost
open scoped InnerProductSpace
open GibbsSymmetry
variable {p : Parameters} {K T : Op N} {x z : Mat N} {r c : ℝ}
variable {m f : ℕ} {α γ : ℝ} {y : Space N}
local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z
local notation "F" => restrict g m
local notation "E" => error x z

open Filter
open scoped Topology

def fraction (p : Parameters) := min p.radius (1/4)

theorem fraction_pos (p : Parameters) : 0 < fraction p :=
  lt_min p.radius_pos (by norm_num)

theorem slice_size (p : Parameters) (N : ℕ) :
    ⌊fraction p*N⌋₊ ≤ ⌊p.radius*N⌋₊ ∧ 4*⌊fraction p*N⌋₊ ≤ N := by
  have hn := Nat.cast_nonneg (α:=ℝ) N
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)
  have hh : (⌊fraction p*N⌋₊:ℝ) ≤ 1/4*N :=
    (Nat.floor_le (mul_nonneg (fraction_pos p).le hn)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)
  exact_mod_cast (show 4*(⌊fraction p*N⌋₊:ℝ) ≤ N by linarith only [hh])

theorem tiny (hn : 0 < N) (hq : (N:ℝ)*q ≤ 1) (x z : Mat N) :
    q ≤ error x z := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu : (0:ℝ) < N := by positivity
  apply le_trans _ (error_min x z)
  apply le_trans ((le_div_iff₀ hu).mpr (show q*N ≤ 1 by linarith only [hq]))
  exact (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos_of_pos hu)
    (Real.sqrt_le_self_iff.mpr (Or.inr hN))).trans
    (div_le_div_of_nonneg_right (GraphEnergy.cost_one x x z) (Real.sqrt_nonneg _))

theorem cutoff (p : Parameters) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ N : ℕ in atTop, 32 ≤ N ∧
      ∀ (K : Op N) (x z : Mat N), Admissible p K x z →
        GraphEnergy.cost x x z ≤ ε*N →
        ∃ m f : ℕ, ∃ α γ r : ℝ, (m ≤ ⌊p.radius*N⌋₊ ∧ 4*m ≤ N) ∧
          Barrier (restrict (generator K p.J x z) m) m f α γ r ∧
          N * escape N f (GraphEnergy.cost x x z) p.formScale r ≤ error x z := by
  obtain ⟨σ,γ,d,r,h⟩ := scale_exists p.form_pos.le p.slope_pos p.slack_pos.le (fraction_pos p)
  refine ⟨σ,h.fraction,?_⟩
  have hs := tendsto_pow_const_mul_const_pow_of_lt_one 1 h.rate_range.1.le h.rate_range.2
  filter_upwards [h.eventual,eventually_ge_atTop 32,hs.eventually_lt_const zero_lt_one]
    with N hv hn hq
  refine ⟨hn,?_⟩
  intro K x z ha hr
  obtain ⟨h₀,h₁⟩ := slice_size p N
  have hc : Coercive (generator K p.J x z) ⌊fraction p*N⌋₊
      (GraphEnergy.cost x x z) p.slope p.slack := fun v hx => ha.coercive v (hx.mono h₀)
  rw [pow_one] at hq
  exact ⟨_,_,_,_,_,⟨h₀,h₁⟩,h.barrier hv.1 hr ha.controlled hc,
    (hv.2 _ hr).trans (tiny ha.size hq.le x z)⟩

end Squeezing.GraphSpin.Angle
