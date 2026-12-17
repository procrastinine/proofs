import Kpz.ThermalPressure.RowResolution

/-!
# Summing the width dependence at and away from vanishing speed
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

lemma active_bound (hm : 1 ≤ M) (hi : i ∈ rowSupport d M) :
    width i ≤ 3*M := by
  have hl : i.2+1 ≤ ⌊3*M⌋₊ := mem_range.mp (mem_product.mp hi).2
  exact (by simpa only [width,Nat.cast_succ] using
    (show ((i.2+1:ℕ):ℝ) ≤ 3*M from
      (Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity))))

lemma bill_nonneg (d : ℕ) (M : ℝ) (hA : 0 ≤ A) (J : ℂ) (r : ℕ) :
    0 ≤ bill d M A J r := by
  refine sum_nonneg fun i _ => ?_
  have := width_pos i
  have := price_nonneg hA J i
  positivity

/-- Momentum, including the additional full power if the leading term
cancels in a linear combination. -/
lemma bill_zero (d : ℕ) (hm : 1 ≤ M) (hA : 0 ≤ A) (J : ℂ) :
    bill d M A J 0 ≤ 3*d*M * (π*A*(1+‖J‖*(3*M))) := by
  have hp : 0 ≤ π*A*(1+‖J‖*(3*M)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rowSupport_card d hm) hp)
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [pow_zero,div_one,price,←mul_assoc]
  gcongr
  exact active_bound hm hi

lemma harmonic_sum (d : ℕ) (hm : 1 ≤ M) :
    (∑ i ∈ rowSupport d M, (1:ℝ) / width i) ≤ d*(1+log (3*M)) := by
  have hp : 1 ≤ ⌊3*M⌋₊ := Nat.le_floor (by push_cast;linarith)
  have hk : 0 < (⌊3*M⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊3*M⌋₊ by omega)
  have he (a : Fin (d-1)) :
      (∑ j ∈ range ⌊3*M⌋₊, (1:ℝ) / width (d:=d) (a,j)) = _root_.harmonic ⌊3*M⌋₊ := by
    simp only [_root_.harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    simp only [width,Nat.cast_add,Nat.cast_one,one_div]
  rw [rowSupport,sum_product]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hv := (harmonic_le_one_add_log ⌊3*M⌋₊).trans
    (add_le_add le_rfl (Real.log_le_log hk (Nat.floor_le (by positivity))))
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1)
      (by have := Real.log_nonneg (by linarith : 1 ≤ 3*M);positivity))

/-- For time, the two terms cost a harmonic sum and the leading
coefficient times the width. This estimate also applies to higher jets. -/
lemma bill_time (d : ℕ) (hm : 1 ≤ M) (hA : 0 ≤ A) (J : ℂ) (hr : 1 ≤ r) :
    bill d M A J r ≤ π*A*(d*(1+log (3*M))+3*d*M*‖J‖) := by
  have hx : (∑ i ∈ rowSupport d M, ((1:ℝ)/width i + ‖J‖)) ≤
      d*(1+log (3*M))+3*d*M*‖J‖ := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (harmonic_sum d hm)
      (mul_le_mul_of_nonneg_right (rowSupport_card d hm) (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hw := width_pos i
  have hp := price_nonneg hA J i
  refine (div_le_div_of_nonneg_left (by positivity) hw
    (le_self_pow₀ (width_one i) (by omega : r ≠ 0))).trans_eq ?_
  unfold price
  field_simp

end RowSum

end Kpz.ThermalPressure
