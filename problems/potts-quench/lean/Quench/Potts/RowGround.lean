module

public import Quench.Potts.RowSpectrum
public import Quench.FK.Cold
public import Quench.Matrices.HeatLeading

/-!
# Counting the ground line by the zero-temperature limit
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

theorem Vacuum.heat_trace_limit :
    Tendsto (fun t : ℝ => trace (heat (finRotate n) Ω.energy t (C := C))) atTop (𝓝 1) := by
  have hu := (FK.Network.Ground.ofVacuum Ω).heat_limit (by intro j;exact one_pos)
  have ht : Tendsto (fun t => heat (finRotate n) Ω.energy t (C := C)) atTop
      (𝓝 (Perron.projection Ω.x)) := by
    exact hu.congr' (Eventually.of_forall (fun t => FK.Network.uniform_heat (finRotate n) _ t))
  simpa only [Perron.trace_one Ω.pos] using Heat.trace_limit ht

variable (S : RowSpectrum C n)

theorem RowSpectrum.ground_count (hl : 0 ≤ l) (hl' : l < π/2) :
    (∑ i, if 0 < (S.line i).gap Ω l then 0 else (1:ℝ)) = 1 := by
  have h₁ := Ω.heat_trace_limit.comp (tendsto_id.atTop_div_const (velocity_pos hl hl'))
  have h₂ (i : Fin n → C) : Tendsto (fun t : ℝ => exp (-(t * (S.line i).gap Ω l)))
      atTop (𝓝 (if 0 < (S.line i).gap Ω l then 0 else 1)) := by
    split
    · rename_i hi
      simpa only [zero_sub,mul_neg] using Heat.vanish hi
    · rename_i hi
      rw [le_antisymm (not_lt.mp hi) ((S.line i).gap_nonneg Ω hl hl')]
      simp
  refine tendsto_nhds_unique (tendsto_finsetSum univ (fun i _ => h₂ i)) (h₁.congr' ?_)
  exact Eventually.of_forall fun t => S.heat_trace Ω l t

theorem RowSpectrum.heat_mono (hl : 0 ≤ l) (hl' : l < π/2) {s t : ℝ} (hst : s ≤ t) :
    trace (heat (finRotate n) Ω.energy (t / velocity l) (C := C)) ≤
    trace (heat (finRotate n) Ω.energy (s / velocity l) (C := C)) := by
  obtain ⟨A⟩ := row_spectrum C n
  rw [A.heat_trace Ω l t,A.heat_trace Ω l s]
  exact sum_le_sum fun i _ =>
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst ((A.line i).gap_nonneg Ω hl hl')))

end Quench.Potts
end
