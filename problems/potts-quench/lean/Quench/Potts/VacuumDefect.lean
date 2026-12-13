module

public import Quench.Potts.FiniteSpeed

/-!
# The thermodynamic slope and the excess energy of inserting one site
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {n : ℕ}
  (P : Bulk l)

theorem Bulk.slope_eq (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    P.slope = -(2*slopeCost l) + clock l * (2 - bulkEnergy C) := by
  let f (k : ℕ) := ((ringVacuum C k).line.initial l - k * P.slope)/k
  have h₀ : Tendsto f atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := (q C - 1)/4*π)).div_atTop
      tendsto_natCast_atTop_atTop).div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact div_nonneg ((ringVacuum C k).energy_estimate P hk hq hl hl').1 (by positivity)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_le_div_of_nonneg_right ((ringVacuum C k).energy_estimate P hk hq hl hl').2
      (by positivity)
  have h₁ := (((Vacuum.energy_limit (ringVacuum C)).const_sub 2).const_mul
    (clock l)).const_add (-(2*slopeCost l)) |>.sub_const P.slope
  refine (sub_eq_zero.mp (tendsto_nhds_unique (h₁.congr' ?_) h₀)).symm
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold f
  rw [RowLine.initial, Vacuum.line_energy, Fintype.card_fin]
  field_simp

/-- A uniform bound for the Casimir energy throughout the physical family. -/
theorem Vacuum.casimir (Ω : Vacuum (finRotate n) C) (hn : 0 < n)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 ≤ n * bulkEnergy C - Ω.energy ∧
      n * (n * bulkEnergy C - Ω.energy) ≤ (q C-1)/2 * velocity l := by
  refine ⟨sub_nonneg.mpr (Ω.energy_ceiling hn), ?_⟩
  let P := Factor.normalization hl hl'
  have he := (Ω.energy_estimate P hn hq hl hl').2
  rw [RowLine.initial, Fintype.card_fin, Ω.line_energy, P.slope_eq hq hl hl',
    le_div_iff₀ (by positivity)] at he
  rw [velocity, ← mul_div_assoc,le_div_iff₀ (by have := clock_pos hl hl'; positivity)]
  linarith

theorem Vacuum.insertion (Ω : Vacuum (finRotate n) C) (Y : Vacuum (finRotate (n+1)) C)
    (hn : 2 ≤ n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    0 ≤ Y.energy - Ω.energy - bulkEnergy C ∧
    (n:ℝ)^2 * (Y.energy - Ω.energy - bulkEnergy C) ≤ 9*(q C-1)/2 * velocity l := by
  refine ⟨sub_nonneg.mpr (insertion_floor (by omega) Ω Y), ?_⟩
  rw [Ω.energy_as_cost, Y.energy_as_cost, show (9:ℝ)*(q C-1)/2 * velocity l =
    9 * ((q C-1)/2 * velocity l) by ring]
  exact (ringEnergy C).excess_bound
    (fun k hk => ((ringVacuum C k).casimir hk hq hl hl').2) hn

end Quench.Potts
end
