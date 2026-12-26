import Kpz.Hubbard.FreeLimits

/-!
# Bulk expectations in the free Gibbs state

For a fixed local matrix, either end of the interval may recede at
any rate. This identifies both the kinetic energy and every spin pair
in the bulk expression for the overlap with the free interval limits.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard


variable (U z β : ℝ) {m : ℕ}

def freeWindow (A : Obs 4 (m+1)) (l r : ℕ) :=
  gibbs (freeExponent U β (chemical z) (l+m+r)) 1
    (padL 4 0 (l+m+r+1) l (m+1) A)

theorem free_window_limit (A : Obs 4 (m+1)) {l r : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) :
    let θ := (neutral_spin U z).exponent (hubbard U 0) β
    Tendsto (fun i => freeWindow U z β A (l i) (r i)) atTop (𝓝 (bulkValue θ 1 A)) := by
  intro θ
  have h₁ : Tendsto (fun i => openWindow θ 1 A (l i) (r i)) atTop (𝓝 (bulkValue θ 1 A)) := by
    apply bulk_tendsto
    intro c
    filter_upwards [hl.eventually (eventually_ge_atTop c),hr.eventually (eventually_ge_atTop c)]
      with i hi hj using ⟨_,_,hi,hj,rfl⟩
  have h₂ : Tendsto (fun i => freeWindow U z β A (l i) (r i) - openWindow θ 1 A (l i) (r i))
      atTop (𝓝 0) := by
    obtain ⟨L⟩ := buffer_exists (one_le_correctionBound θ (1/2))
    let ρ := max (1/2:ℝ) L.q⁻¹
    have hρ : 1/2 ≤ ρ := le_max_left _ _
    have hρ' : ρ < 1 := max_lt (by norm_num) (inv_lt_one_of_one_lt₀ L.rate)
    have hρ₀ : 0 < ρ := by linarith
    let p := (β:ℂ) • onsite U 0 - chemical z
    have hp : 0 < boundaryPrice L ‖p‖ := boundaryPrice_pos L _
    have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ').const_mul
      (boundaryPrice L ‖p‖ * ‖A‖)
    rw [mul_zero] at hd
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := (hd.eventually (gt_mem_nhds hε)).exists
    filter_upwards [hr.eventually (eventually_ge_atTop (3*k+2))] with i hi
    rw [dist_zero_right,freeWindow,free_exponent_eq,openWindow]
    refine (last_field_change θ 1 (last_real U z β) L hρ (le_max_right _ _)
      (pad_before A) (r:=k) (by omega)).trans_lt (lt_of_le_of_lt ?_ hk)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_padL_le (by omega) 0 A) hp.le) (by positivity)
  simpa only [sub_add_cancel,zero_add] using h₂.add h₁

def freeValue (A : Obs 4 (m+1)) := limUnder atTop (fun i => freeWindow U z β A i i)

lemma freeValue_eq (A : Obs 4 (m+1)) (hb : β ≠ 0) :
    freeValue U z β A = bulkValue (hubbard U (z/β)) β A := by
  apply Tendsto.limUnder_eq
  have h := free_window_limit U z β A tendsto_id tendsto_id
  have he : bulkValue ((neutral_spin U z).exponent (hubbard U 0) β) 1 A =
      bulkValue (hubbard U (z/β)) β A := by
    simp only [bulkValue,openWindow,Pattern.Neutral.exponent_eq _ _ hb,gibbs_scale,chemical_energy]
  rw [← he]
  exact h

theorem free_bulk_formula (hU : U ≠ 0) (hb : β ≠ 0) :
    spinResponse U z β =
      (-(freeValue U z β kinetic).re / 4 -
        2*U*∑' j : ℕ, ((j+1:ℕ):ℝ) * (freeValue U z β (pairMatrix (spin 2) (j+1))).re) / β := by
  simp only [spinResponse_bulk U z β hU hb,freeValue_eq U z β _ hb,spinCorrelation,Int.natAbs_natCast]


end Kpz.Hubbard
