module

public import Quench.Protocol.Tube

/-!
# Convergence throughout the duration tube

Every complex time vector of strictly positive depths lies on a line
through an interval of imaginary data. In particular this includes
the common downward displacements of arbitrary signed real durations.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {J ι : Type*} [Fintype J] {l : Filter ι}
    {F : ι → (J → ℂ) → ℂ} {B : ℝ} {u t : J → ℝ}

omit [Fintype J] in
theorem along_depth (u t : J → ℝ) (z : ℂ) (j : J) :
    depth (along (imaginary u) (actual t) z) j = u j + (-z.im)*t j := by
  simp [depth,along,imaginary,down_im,actual,mul_im,add_comm]

omit [Fintype J] in
theorem along_imaginary (u t : J → ℝ) (s : ℝ) :
    along (imaginary u) (actual t) (down s) = imaginary (fun j => u j + s*t j) := by
  ext1 j
  unfold along actual imaginary down
  push_cast
  ring

theorem Tube.interior (h : Tube l F B) (hs : Slice l F B)
    {v : J → ℂ} (hv : depth v ∈ durations J B) : Tendsto (fun i => F i v) l (𝓝 0) := by
  let u := depth v
  let t (j) := (v j).re
  obtain ⟨r,hr,hv'⟩ := duration_perturbation hv t
  obtain ⟨K,hK,hb⟩ := h.bound
  have he : along (imaginary u) (actual t) 1 = v := by
    ext1 j
    simp [along,imaginary,actual,down,u,t,depth,add_comm]
  rw [← he,← ofReal_one]
  refine vertical_criterion (F := fun i z => F i (along (imaginary u) (actual t) z))
    (fun i => h.entire _ _ _) hr hK ?_ ?_ 1
  · filter_upwards [hb] with i hi
    intro z hz
    have ha := hv' (-z.im) (by rw [abs_neg,abs_lt];exact hz)
    apply hi
    simp only [budget,Set.mem_ofPred_eq,along_depth]
    exact ⟨fun j => (ha.1 j).le,ha.2.le⟩
  intro s hst
  simp only [along_imaginary]
  exact hs _ (hv' s hst)

def moved (t : J → ℝ) (x : ℝ) (j : J) := t j+x

omit [Fintype J] in
theorem moved_actual (t : J → ℝ) (x : ℝ) :
    along (actual t) 1 x = actual (moved t x) := by
  ext1 j
  simp [along,actual,moved]

omit [Fintype J] in
theorem moved_depth (t : J → ℝ) (z : ℂ) (j : J) : depth (along (actual t) 1 z) j = -z.im := by
  simp [depth,along,actual]

theorem small_duration_radius (J : Type*) [Fintype J] (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| ≤ r → (∑ _j : J, s) < B := by
  have hc : Continuous (fun s : ℝ => ∑ _j : J, s) := by fun_prop
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp
    ((hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hB)))
  refine ⟨a/2,half_pos ha,fun s hh => hs ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  exact hh.trans_lt (half_lt_self ha)

theorem Tube.vertical (h : Tube l F B) (hs : Slice l F B) (t : J → ℝ) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      (∀ᶠ i in l, ∀ z ∈ halfDisk r, ‖F i (along (actual t) 1 z)‖ ≤ K) ∧
      ∀ s ∈ Ioo 0 r, Tendsto (fun i => F i (along (actual t) 1 (down s))) l (𝓝 0) := by
  obtain ⟨r,hr,hm⟩ := small_duration_radius J h.positive
  obtain ⟨K,hK,hb⟩ := h.bound
  refine ⟨r,K,hr,hK.le,?_,fun s hs' => h.interior hs ?_⟩
  · filter_upwards [hb] with i hi
    intro z hz
    have hh := halfDisk_mem.mp hz
    apply hi
    simp only [budget,Set.mem_ofPred_eq,moved_depth]
    exact ⟨fun _ => neg_nonneg.mpr hh.2,(hm (-z.im) (by rw [abs_neg];exact (abs_im_le_norm z).trans hh.1)).le⟩
  simp only [durations,Set.mem_ofPred_eq,moved_depth,down_im,neg_neg]
  exact ⟨fun _ => hs'.1,hm s (by rw [abs_of_pos hs'.1];exact hs'.2.le)⟩

end Quench.Protocol
end
