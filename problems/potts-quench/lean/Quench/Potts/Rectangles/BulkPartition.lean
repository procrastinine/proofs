module

public import Quench.Potts.HeatAspect
public import Quench.Potts.Columns.Minorization
public import Quench.Potts.RingFreeEnergy
public import Quench.Potts.VacuumDefect

/-!
# A common normalization for the spatial and thermal transfer directions
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

namespace Spatial

theorem ring_shift (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (e E β : ℝ) (n : ℕ) :
    ring C e β n = exp (β * (n * e - E)) * trace (heat (C := C) (finRotate n) E β) := by
  rw [ring,heat_eq,heat_eq,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  ring

theorem log_ring (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (e β : ℝ) (n : ℕ) :
    log (ring C e β n) = β * (n * e) - freeAction C β n := by
  rw [ring_shift C e 0,log_mul (exp_pos _).ne' (heat_trace_pos _ _ _).ne',log_exp,sub_zero,
    freeAction,sub_neg_eq_add]

theorem ring_log_convex (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (e : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hn : 0 < n) :
    (ring C e β (n+1))^2 ≤ ring C e β n * ring C e β (n+2) := by
  rw [← log_le_log_iff (pow_pos (ring_pos C _ _ _) _)
    (mul_pos (ring_pos C _ _ _) (ring_pos C _ _ _)),log_pow,
    log_mul (ring_pos C _ _ _).ne' (ring_pos C _ _ _).ne',log_ring,log_ring,log_ring]
  have h := (ringAction C hβ).concave n hn
  simp only [ringAction] at h
  push_cast
  linarith

end Spatial

open Spatial

namespace Calibrated
include D

theorem rate_eq (L : RowLine C (finRotate n)) :
    L.rate P = (L.energy - n * bulkEnergy C)/velocity l := by
  rw [RowLine.rate,RowLine.initial,Fintype.card_fin,P.slope_eq D.count D.ang D.acute,
    velocity,div_div_eq_mul_div]
  ring

theorem vacuum_rate (hn : 0 < n) :
    0 ≤ -Ω.line.rate P ∧ -Ω.line.rate P ≤ penalty C / n := by
  rw [D.rate_eq Ω.line,Ω.line_energy,← neg_div,neg_sub]
  have hv := velocity_pos D.ang D.acute
  have h := Ω.casimir hn D.count D.ang D.acute
  refine ⟨div_nonneg h.1 hv.le,?_⟩
  rw [div_le_div_iff₀ hv (by positivity),mul_comm _ (n:ℝ)]
  exact h.2

theorem partition (n : ℕ) (t : ℝ) :
    ring C (bulkEnergy C) (t/velocity l) n =
      exp (t * (-(ringVacuum C n).line.rate P)) * heatSize C l n t := by
  rw [ring_shift C _ (ringVacuum C n).energy,D.rate_eq,(ringVacuum C n).line_energy,heatSize]
  congr 2
  ring

theorem partition_sum (S : RowSpectrum C n) (t : ℝ) :
    ring C (bulkEnergy C) (t/velocity l) n = ∑ i, exp (-(t * (S.line i).rate P)) := by
  rw [D.partition,heatSize,S.heat_trace (ringVacuum C n) l t,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← exp_add,(S.line i).gap_eq _ P]
  congr 1
  ring

theorem partition_le (hn : 0 < n) (ht : 0 ≤ t) (hb : t ≤ b*n) :
    ring C (bulkEnergy C) (t/velocity l) n ≤ exp (b * penalty C) * heatSize C l n t := by
  rw [D.partition]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (heatSize_pos C l n t).le
  refine (mul_le_mul_of_nonneg_left (D.vacuum_rate (ringVacuum C n) hn).2 ht).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_right_comm b]
  exact mul_le_mul_of_nonneg_right hb (penalty_nonneg C)

theorem heatSize_le (hn : 0 < n) (ht : 0 ≤ t) :
    heatSize C l n t ≤ ring C (bulkEnergy C) (t/velocity l) n := by
  rw [D.partition]
  exact le_mul_of_one_le_left (heatSize_pos _ _ _ _).le
    (one_le_exp_iff.mpr (mul_nonneg ht (D.vacuum_rate (ringVacuum C n) hn).1))

end Calibrated

end Quench.Potts
end
