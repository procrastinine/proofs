module

public import Quench.Potts.RingBulk
public import Quench.Matrices.PottsHeat

/-!
# Finite-temperature free energy of the periodic Potts chain

The same inequalities in the spatial direction control the free energy
at every positive inverse temperature. A bound by the logarithm of the
local dimension allows the inverse temperature and the number of sites
to tend to infinity jointly.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Filter Topology

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]

/-- The negative logarithm of the canonical partition function. -/
def freeAction (t : ℝ) (n : ℕ) : ℝ :=
  - Real.log (trace (heat (C := C) (finRotate n) 0 t))

theorem freeAction_eq (t : ℝ) (n : ℕ) :
    freeAction C t n = 2 * t * n - Real.log (trace (rawHeat (C := C) (finRotate n) t)) := by
  rw [freeAction, heat_eq, Matrix.trace_smul, smul_eq_mul,
    Real.log_mul (Real.exp_pos _).ne' ((ringVacuum C n).trace_positive t).ne',
    Real.log_exp, Fintype.card_fin]
  ring

variable {t : ℝ}

theorem freeAction_ceiling (t : ℝ) (n : ℕ) : freeAction C t n ≤ t * (ringEnergy C).cost n := by
  have h := Real.log_le_log (Real.exp_pos _) ((ringVacuum C n).trace_lower t)
  rw [Real.log_exp] at h
  rw [freeAction_eq, ← (ringVacuum C n).energy_as_cost, Vacuum.energy, Fintype.card_fin]
  linarith

theorem freeAction_floor (ht : 0 ≤ t) (n : ℕ) :
    t * (ringEnergy C).cost n - n * Real.log (q C) ≤ freeAction C t n := by
  have h := Real.log_le_log ((ringVacuum C n).trace_positive t)
    ((ringVacuum C n).trace_upper ht)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  rw [freeAction_eq, ← (ringVacuum C n).energy_as_cost, Vacuum.energy, Fintype.card_fin, q]
  linarith

/-- The temperature-dependent cost has the same reflection inequalities as
the ground energy. -/
def ringAction (ht : 0 ≤ t) : RingCost where
  cost := freeAction C t
  concave n hn := by
    have h := Real.log_le_log (pow_pos ((ringVacuum C (n+1)).trace_positive t) 2)
      (heat_log_convex hn ht)
    rw [Real.log_mul ((ringVacuum C n).trace_positive t).ne'
      ((ringVacuum C (n+2)).trace_positive t).ne', Real.log_pow, Nat.cast_ofNat] at h
    simp only [freeAction_eq, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  double n hn := by
    rw [← two_mul n]
    have h := Real.log_le_log ((ringVacuum C (2*n)).trace_positive t)
      (trace_multiples hn (by decide : 0 < 2) ht)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    simp only [freeAction_eq, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  bound := by
    refine ⟨t * bulkEnergy C, fun n hn => ?_⟩
    rw [mul_right_comm, mul_assoc]
    exact (freeAction_ceiling C t n).trans
      (mul_le_mul_of_nonneg_left ((ringEnergy C).upper hn) ht)

theorem freeAction_limit (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => freeAction C t n / n) atTop (𝓝 (ringAction C ht).bulk) :=
  (ringAction C ht).limit

theorem freeEnergy_bounds (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (ringEnergy C).density n - Real.log (q C) / t ≤ freeAction C t n / n / t ∧
    freeAction C t n / n / t ≤ (ringEnergy C).density n := by
  have hp : (0 : ℝ) < n := by positivity
  unfold RingCost.density
  constructor
  · rw [le_div_iff₀ ht, le_div_iff₀ hp]
    apply le_trans _ (freeAction_floor C ht.le n)
    field_simp
    exact le_of_eq (by ring)
  · rw [div_le_iff₀ ht, div_le_iff₀ hp]
    apply le_trans (freeAction_ceiling C t n)
    field_simp
    exact le_of_eq (by ring)

theorem freeEnergy_joint_limit {α : Type*} {l : Filter α}
    {β : α → ℝ} {N : α → ℕ} (hβ : Tendsto β l atTop) (hN : Tendsto N l atTop) :
    Tendsto (fun x => freeAction C (β x) (N x) / N x / β x) l (𝓝 (bulkEnergy C)) := by
  have h := (ringEnergy C).limit.comp hN
  have he := (tendsto_const_nhds (x := Real.log (q C))).div_atTop hβ
  have h' := h.sub he
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
  · filter_upwards [hβ.eventually (eventually_gt_atTop 0), hN.eventually (eventually_gt_atTop 0)]
      with x ht hn
    exact (freeEnergy_bounds C ht hn).1
  · filter_upwards [hβ.eventually (eventually_gt_atTop 0), hN.eventually (eventually_gt_atTop 0)]
      with x ht hn
    exact (freeEnergy_bounds C ht hn).2

theorem bulk_freeEnergy_bounds (ht : 0 < t) :
    bulkEnergy C - Real.log (q C) / t ≤ (ringAction C ht.le).bulk / t ∧
    (ringAction C ht.le).bulk / t ≤ bulkEnergy C := by
  have h := (freeAction_limit C ht.le).div_const t
  have he := (ringEnergy C).limit
  constructor
  · refine le_of_tendsto_of_tendsto (he.sub_const _) h ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (freeEnergy_bounds C ht hn).1
  · refine le_of_tendsto_of_tendsto h he ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (freeEnergy_bounds C ht hn).2

end Quench.Potts
