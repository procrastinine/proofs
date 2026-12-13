module

public import Quench.Potts.BulkCost

/-!
# Recovering the leading energy correction at every length from the even subsequence
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.RingCost


variable (F : RingCost) {A : ℝ}

theorem scaled_all
    (h : Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ) * F.defect (2*k)) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ) * F.defect n) atTop (𝓝 A) := by
  let u (n : ℕ) := 2*(n/2)
  let v (n : ℕ) := u n + 2
  have h₁ : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have h₂ : Tendsto (fun n : ℕ => n/2+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) h₁
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun _ => by unfold u;omega) h₁
  have hv : Tendsto v atTop atTop := tendsto_atTop_mono (fun _ => by unfold v;omega) hu
  have hf : Tendsto (fun n => (u n:ℝ)*F.defect (u n)) atTop (𝓝 A) := h.comp h₁
  have hg : Tendsto (fun n => (v n:ℝ)*F.defect (v n)) atTop (𝓝 A) := by
    simpa only [Function.comp_def,mul_add,mul_one,u,v] using h.comp h₂
  have small (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
      (hh : Tendsto (fun n => (r n:ℝ)*F.defect (r n)) atTop (𝓝 A)) :
      Tendsto (fun n => F.defect (r n)) atTop (𝓝 0) := by
    refine (hh.div_atTop (tendsto_natCast_atTop_atTop.comp hr)).congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    simp [mul_div_cancel_left₀,hn.ne']
  have hi := hg.sub ((small v hv hg).const_mul 2)
  have hj := hf.add ((small u hu hf).const_mul 2)
  rw [mul_zero,sub_zero] at hi
  rw [mul_zero,add_zero] at hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hj ?_ ?_
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    have he : u n ≤ n := by unfold u;omega
    have hw : n ≤ v n := by unfold v u;omega
    have e : (v n:ℝ) = u n + (2:ℝ) := by simp [v]
    rw [e,add_mul,add_sub_cancel_right]
    exact mul_le_mul (by exact_mod_cast he) (F.defect_le (hn.trans_le he) hw)
      (F.defect_nonneg (by omega)) (by positivity)
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  have he : u n ≤ n := by unfold u;omega
  have hw : n ≤ v n := by unfold v u;omega
  have e : (v n:ℝ) = u n + (2:ℝ) := by simp [v]
  rw [← add_mul,← e]
  exact mul_le_mul (by exact_mod_cast hw) (F.defect_le hn he)
    (F.defect_nonneg (by omega)) (by positivity)

end Quench.RingCost
end
