module

public import Quench.Three.ColumnLimit
public import Quench.Potts.Rectangles.ThermalBulkLimit

/-!
# The low-temperature free energy of the three-state quantum chain
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

theorem log_limit : Tendsto (fun L => log (torusLimit L)/L) atTop (𝓝 (2*π/15)) := by
  have h := (log_torus_asymptotic.div_atTop tendsto_id).add_const (2*π/15)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [id_eq,sub_div,mul_div_cancel_right₀ _ hL.ne',sub_add_cancel]

theorem log_diff_limit :
    Tendsto (fun L => (log (torusLimit (2*L)) - log (torusLimit L))/L)
      atTop (𝓝 (2*π/15)) := by
  have ht : Tendsto (fun L : ℝ => 2*L) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have h := ((log_limit.comp ht).const_mul 2).sub log_limit
  rw [show 2*(2*π/15) - 2*π/15 = 2*π/15 by ring] at h
  exact h.congr fun L => by dsimp;ring

theorem aspect_length (hL : 0 < L) :
    Tendsto (fun t : ℝ => ⌊L*t⌋₊) atTop atTop ∧
      Tendsto (fun t : ℝ => (⌊L*t⌋₊:ℝ)/t) atTop (𝓝 L) :=
  ⟨tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hL),
    tendsto_nat_floor_mul_div_atTop hL.le⟩

theorem pressure_scaled :
    Tendsto (fun t => t * excessPressure Colour (t/velocity ell)) atTop (𝓝 (2*π/15)) := by
  have hv := velocity_pos ell_pos.le ell_upper
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨L,hL,hL'⟩ := ((eventually_gt_atTop 0).and
      (log_diff_limit.eventually (lt_mem_nhds ha))).exists
    have ⟨hn,hr⟩ := aspect_length hL
    have ht := (ring_scaled hn hL hr).log (torusLimit_pos hL).ne'
    have hd := (ring_scaled ((times_atTop (by decide : 0 < 2)).comp hn)
      (by positivity : 0 < 2*L) (twice_ratio hr)).log
      (torusLimit_pos (show 0 < 2*L by positivity)).ne'
    have h := (hd.sub ht).div hr hL.ne'
    filter_upwards [eventually_gt_atTop 0,hn.eventually (eventually_gt_atTop 0),
      h.eventually (lt_mem_nhds hL')] with t ht' hn' he
    refine lt_of_lt_of_le he ?_
    rw [Pi.div_apply, div_le_iff₀ (by positivity),mul_comm t, mul_assoc,
      mul_div_cancel₀ _ ht'.ne',mul_comm (excessPressure Colour _)]
    exact (pressure_sandwich Colour (div_nonneg ht'.le hv.le) hn').1
  intro a ha
  obtain ⟨L,hL,hL'⟩ := ((eventually_gt_atTop 0).and
    (log_limit.eventually (gt_mem_nhds ha))).exists
  have ⟨hn,hr⟩ := aspect_length hL
  have h := ((ring_scaled hn hL hr).log (torusLimit_pos hL).ne').div hr hL.ne'
  filter_upwards [eventually_gt_atTop 0,hn.eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds hL')] with t ht hn' he
  refine lt_of_le_of_lt ?_ he
  rw [Pi.div_apply, le_div_iff₀ (by positivity),mul_comm t, mul_assoc,
    mul_div_cancel₀ _ ht.ne',mul_comm]
  exact (pressure_sandwich Colour (div_nonneg ht.le hv.le) hn').2

theorem pressure :
    Tendsto (fun β => β * excessPressure Colour β) atTop (𝓝 (2*π/(15*velocity ell))) := by
  have hv := velocity_pos ell_pos.le ell_upper
  have h := (pressure_scaled.comp (tendsto_id.const_mul_atTop hv)).div_const (velocity ell)
  rw [div_div] at h
  exact h.congr fun β => by
    simp only [Function.comp_apply,id_eq,mul_div_cancel_left₀ _ hv.ne']
    field_simp

theorem free_energy :
    Tendsto (fun β => β^2 * (bulkEnergy Colour - bulkAction Colour β/β))
      atTop (𝓝 (4*π/(45*√3))) := by
  have h := pressure
  rw [speed,show 2*π/(15*(3*√3/2)) = 4*π/(45*√3) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [excessPressure]
  field_simp

end Quench.Potts.Three
end
