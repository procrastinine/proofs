import Kpz.ThermalPressure.Neighbour

/-!
# Complex disks within a smaller sector
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

lemma scale_change (i : RowIndex d) (z w : ℂ) :
    scale i z ≤ scale i w + ‖w-z‖ := by
  rw [scale,scale,add_assoc]
  refine add_le_add le_rfl ?_
  have he := abs_le.mp (Complex.abs_re_le_norm (w-z))
  rw [Complex.sub_re] at he
  exact abs_le.mpr ⟨by linarith [neg_le_abs w.re],by linarith [le_abs_self w.re]⟩

lemma vertical_distance (z : ℂ) : ‖z - (z.re:ℂ)‖ = |z.im| := by
  rw [show z - (z.re:ℂ) = z.im * Complex.I by apply Complex.ext <;> simp,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

variable {P : RowIndex d → ℂ → Prop}

lemma Remote.thick (h : Remote P) :
    ∃ A : ℝ, 4 ≤ A ∧ Remote fun (i : RowIndex d) z =>
      ∀ w : ℂ, ‖w-z‖ ≤ scale i z / A → P i w := by
  obtain ⟨R,hR,h⟩ := h
  have hp : 0 < 4*R := by linarith
  refine ⟨4*R,by linarith,4*R,by linarith,?_⟩
  intro i z hz w hw
  rw [le_div_iff₀ hp] at hw
  have ht : |w.im| ≤ |z.im| + ‖w-z‖ := by
    have hu := abs_le.mp (Complex.abs_im_le_norm (w-z))
    rw [Complex.sub_im] at hu
    exact abs_le.mpr ⟨by linarith [neg_le_abs z.im], by linarith [le_abs_self z.im]⟩
  apply h
  nlinarith [scale_change i z w,norm_nonneg (w-z),
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ R)]

lemma Remote.disk (h : Remote P) :
    Remote fun (i : RowIndex d) z =>
      ∃ r : ℝ, 0 < r ∧ z ∈ ball (z.re:ℂ) r ∧ ∀ w ∈ ball (z.re:ℂ) r, P i w := by
  obtain ⟨A,hA,H⟩ := h.thick
  have hp : 0 < A := by linarith
  refine (H.and (show Remote (fun (i : RowIndex d) z =>
    2*A*(1+|z.im|) ≤ scale i z) from ⟨_,by linarith,fun _ _ h => h⟩)).mono ?_
  intro i z ht
  refine ⟨1+|z.im|,by positivity,?_,fun w hw => ht.1 w ?_⟩
  · rw [mem_ball,dist_eq_norm,vertical_distance]
    linarith
  rw [mem_ball,dist_eq_norm] at hw
  rw [le_div_iff₀ hp]
  have he := norm_sub_le_norm_sub_add_norm_sub w (z.re:ℂ) z
  rw [norm_sub_rev (z.re:ℂ) z,vertical_distance] at he
  have hf := mul_le_mul_of_nonneg_left (show ‖w-z‖ ≤ 2*(1+|z.im|) by linarith) hp.le
  linarith [ht.2]

lemma equality_disk {f g : ℂ → ℂ} {r x : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball (x:ℂ) r)) (hg : AnalyticOnNhd ℂ g (ball (x:ℂ) r))
    (he : ∀ u : ℝ, (u:ℂ) ∈ ball (x:ℂ) r → f u = g u) (hz : z ∈ ball (x:ℂ) r) :
    f z = g z := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_ball (x:ℂ) r).isPreconnected (mem_ball_self hr) ?_ hz
  rw [frequently_nhdsWithin_iff,frequently_iff]
  intro T ht
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (ball_mem_nhds (x:ℂ) hr))
  have hm : ((x+δ/2:ℝ):ℂ) ∈ ball (x:ℂ) δ := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨_,(hb hm).1,he _ (hb hm).2,fun hx => by have := Complex.ofReal_injective hx;linarith⟩

def Hol (F : Family d) : Prop := Remote fun i z => AnalyticAt ℂ (F i) z

lemma Hol.ext {F G : Family d} (h : Hol F) (g : Hol G)
    (he : Remote fun i z => ∀ x : ℝ, z = x → F i z = G i z) :
    Remote fun i z => F i z = G i z := by
  refine ((Remote.and h (Remote.and g he)).disk).mono ?_
  rintro i z ⟨r,hr,hz,hg⟩
  exact equality_disk hr (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2.1)
    (fun u hu => (hg u hu).2.2 u rfl) hz

end Kpz.ThermalPressure
