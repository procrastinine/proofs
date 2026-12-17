import Kpz.ModeExclusion.GaugeMesh
import Kpz.Profile.WaveContactLength

/-!
# Recovering the increment from a sequence of finite arc bounds

The function controlling the derivative may have large peaks between
mesh points. Continuity on a fixed arc allows the partition to depend
on this function.
-/

noncomputable section
open Set Filter Finset

namespace Kpz.Profile.Gauge
open Cut.Angle

theorem arc_length {h C : ℝ} {f v : ℝ → ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (hv : ContinuousOn v (Icc 0 h))
    (hd : ∀ s ∈ Icc 0 h, DifferentiableAt ℝ f s ∧ |deriv f s| ≤ v s)
    (hp : ∃ᶠ p : ℕ in atTop, ∑ k, v (node h p k) ≤ C * (p+1:ℝ)) :
    |f h - f 0| ≤ C * h := by
  rcases hh.1.eq_or_lt with he | ht
  · simp [← he]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε hε
  obtain ⟨N,hN⟩ := short_mesh hδ h
  obtain ⟨p,hp,hp'⟩ := (hp.and_eventually (eventually_ge_atTop N)).exists
  have hs (k : Fin (p+1)) : node h p k = mesh h p k := by unfold node mesh; ring
  simp_rw [hs] at hp
  rw [Fin.sum_univ_eq_sum_range (fun i => v (mesh h p i))] at hp
  have hb (i) (hi : i ∈ range (p+1)) :
      |f (mesh h p (i+1)) - f (mesh h p i)| ≤
        (v (mesh h p i) + ε) * (h / (p+1:ℝ)) := by
    obtain ⟨ha,hl,hb⟩ := mesh_order ht hi
    have hf : DifferentiableOn ℝ f (Icc (mesh h p i) (mesh h p (i+1))) :=
      fun y hy => (hd y ⟨ha.trans hy.1,hy.2.trans hb⟩).1.differentiableWithinAt
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hl hf.continuousOn (hf.mono Ioo_subset_Icc_self)
    have hx' : x ∈ Icc 0 h := ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩
    have hy := (hd x hx').2
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hl),mesh_step] at hy
    rw [div_le_iff₀ (by positivity)] at hy
    have hw : dist x (mesh h p i) < δ := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
      exact (sub_lt_sub_right hx.2 _).trans_le (hN p hp' i)
    have hq := hc x hx' _ ⟨ha,hl.le.trans hb⟩ hw
    rw [Real.dist_eq] at hq
    exact hy.trans (mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hq).2]) (by positivity))
  have hu := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
  rw [sum_range_sub (fun i => f (mesh h p i)),mesh_last,mesh_zero,
    ← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hu
  apply hu.trans
  apply (mul_le_mul_of_nonneg_right (add_le_add_left hp _) (by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)+1 by positivity)
    (mul_nonneg hε.le (sub_nonneg.mpr hh.2))]

end Kpz.Profile.Gauge

