module

public import Quench.Potts.Column
public import Quench.Matrices.HeatEigen

/-!
# Periodic ground energies and the bulk upper bound

Exchanging the periods on each finite time mesh and applying the Gram
trace estimate gives a comparison of rings of lengths N and mN at every
inverse temperature. The lowest-energy comparison follows by sending
the inverse temperature to infinity at fixed ring lengths.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Filter Topology
variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {N m : ℕ}

theorem trace_multiples (hN : 0 < N) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    trace (rawHeat (C := C) (finRotate (m*N)) t) ≤
      trace (rawHeat (C := C) (finRotate N) t) ^ m := by
  have h₁ := Heat.trace_limit (rectangle_limit (C := C) (finRotate (m*N)) t)
  have h₂ := Heat.trace_limit (rectangle_limit (C := C) (finRotate N) t)
  refine le_of_tendsto_of_tendsto h₁ (h₂.pow m) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact rectangle_multiple hN hm hn (div_nonneg ht (Nat.cast_nonneg n))

theorem exp_rate {a b d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (t * a) ≤ d * Real.exp (t * b)) : a ≤ b := by
  by_contra! hba
  have hp := sub_pos.mpr hba
  let t := (|Real.log d| + 1) / (a - b)
  have ht : t * (a - b) = |Real.log d| + 1 := div_mul_cancel₀ _ hp.ne'
  have he := h t (by unfold t; positivity)
  rw [← Real.exp_log hd, ← Real.exp_add, Real.exp_le_exp] at he
  linarith [le_abs_self (Real.log d)]

namespace Vacuum

theorem energy_multiples (hN : 0 < N) (hm : 0 < m) (Ω : Vacuum (finRotate N) C)
    (Ω' : Vacuum (finRotate (m*N)) C) : (m : ℝ) * Ω.energy ≤ Ω'.energy := by
  let d : ℝ := Fintype.card (Fin N → C)
  have hd : 0 < d := by unfold d; exact_mod_cast Fintype.card_pos
  have hrate : Ω'.value (G (finRotate (m*N))) ≤ (m : ℝ) * Ω.value (G (finRotate N)) := by
    apply exp_rate (pow_pos hd m)
    intro t ht
    have h := (Ω'.trace_lower t).trans ((trace_multiples hN hm ht).trans
      (pow_le_pow_left₀ (Ω.trace_positive t).le (Ω.trace_upper ht) m))
    rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm (m : ℝ)] at h
    exact h
  simp only [energy, Fintype.card_fin, Nat.cast_mul]
  linarith

theorem energy_bulk (hN : 0 < N) (Ω : Vacuum (finRotate N) C)
    (Y : ∀ n, Vacuum (finRotate n) C) {e : ℝ}
    (h : Tendsto (fun n : ℕ => (Y n).energy / n) atTop (𝓝 e)) :
    Ω.energy ≤ (N : ℝ) * e := by
  have ht : Tendsto (fun m : ℕ => m * N) atTop atTop := by
    apply tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hN) tendsto_id
  refine ge_of_tendsto ((h.comp ht).const_mul (N : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change Ω.energy ≤ (N : ℝ) * ((Y (m*N)).energy / (↑(m*N) : ℝ))
  rw [Nat.cast_mul]
  have he := energy_multiples hN hm Ω (Y (m*N))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_comm (m : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ hn'.ne',
    le_div_iff₀ hm', mul_comm]
  exact he

end Vacuum

end Quench.Potts
