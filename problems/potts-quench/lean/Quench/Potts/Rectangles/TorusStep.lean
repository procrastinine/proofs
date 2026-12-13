module

public import Quench.Potts.Rectangles.ScaledPartition

/-!
# A uniform upper bound on the change in the partition function on adding a site
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

theorem Spatial.log_successor (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (e : ℝ) (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) :
    log (ring C e β (n+1)) - log (ring C e β n) ≤ log (ring C e β n) / n := by
  have h := (ringAction C hβ).increment_lower hn
  simp only [RingCost.increment,ringAction] at h
  rw [le_div_iff₀ (by positivity),log_ring,log_ring,Nat.cast_add,Nat.cast_one]
  linarith

namespace Calibrated

include D

theorem log_advance (hn : 0 < n) (ht : t ≤ u) :
    log (ring C (bulkEnergy C) (u/velocity l) n) -
      log (ring C (bulkEnergy C) (t/velocity l) n) ≤ (u-t)*(penalty C/n) := by
  rw [D.partition n u,D.partition n t,log_mul (exp_pos _).ne' (heatSize_pos _ _ _ _).ne',
      log_mul (exp_pos _).ne' (heatSize_pos _ _ _ _).ne',log_exp,log_exp]
  have hh := log_le_log (heatSize_pos C l n u) (heatSize_mono D.ang D.acute n ht)
  have hv := mul_le_mul_of_nonneg_left (D.vacuum_rate (ringVacuum C n) hn).2
    (sub_nonneg.mpr ht)
  linarith

theorem log_step (hn : 0 < n) (ha : 0 < a) {B : ℝ} (h : torusValue C l n a ≤ B) :
    log (torusValue C l (n+1) a) - log (torusValue C l n a) ≤ (B + a*penalty C) / n := by
  have h₀ := zero_lt_one.trans_le (D.torus_ge hn ha.le)
  have h₁ : log (torusValue C l n a) ≤ B := by linarith [log_le_sub_one_of_pos h₀]
  have ht : 0 ≤ a*n/velocity l :=
    div_nonneg (by positivity) (velocity_pos D.ang D.acute).le
  have hv := D.log_advance (Nat.succ_pos n)
    (show a*n ≤ a*((n+1:ℕ):ℝ) by push_cast;linarith)
  have hr : a*((n+1:ℕ):ℝ) - a*n = a := by push_cast;ring
  rw [hr] at hv
  have hz : a * (penalty C / ((n+1:ℕ):ℝ)) ≤ a * penalty C / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (penalty_nonneg C)
      (by positivity) (by exact_mod_cast Nat.le_succ n)) ha.le
  have hu := (Spatial.log_successor C (bulkEnergy C) hn ht).trans
    (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _))
  rw [add_div]
  unfold torusValue
  linarith

theorem step (hn : 0 < n) (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (h : torusValue C l n a ≤ B) (h' : torusValue C l (n+1) a ≤ B) :
    torusValue C l (n+1) a - torusValue C l n a ≤ (B+a*penalty C)*B/n := by
  let x := torusValue C l (n+1) a
  let y := torusValue C l n a
  have hx : 0 < x := zero_lt_one.trans_le (D.torus_ge (Nat.succ_pos n) ha.le)
  have hy : 0 < y := zero_lt_one.trans_le (D.torus_ge hn ha.le)
  have hg := mul_le_mul_of_nonneg_right (add_one_le_exp (log y - log x)) hx.le
  rw [exp_sub,exp_log hy,exp_log hx,div_mul_cancel₀ _ hx.ne'] at hg
  have hb := zero_lt_one.trans_le hB
  have hs := penalty_nonneg C
  rw [mul_div_right_comm]
  exact (show x-y ≤ (log x-log y)*x by linarith).trans
    (mul_le_mul (D.log_step hn ha h) h' hx.le (by positivity))

theorem step_small (hh : BoundedHeat C l) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, torusValue C l (n+1) a - torusValue C l n a < ε := by
  obtain ⟨B,hB,h⟩ := D.torus_upper hh ha
  have ht : Tendsto (fun n : ℕ => (B+a*penalty C)*B/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds he)] with n hn hu
  exact (D.step hn ha hB (h n hn) (h _ (Nat.succ_pos n))).trans_lt hu

end Calibrated

end Quench.Potts
end
