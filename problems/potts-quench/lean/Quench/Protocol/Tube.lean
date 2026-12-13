module

public import Quench.Protocol.RealInterval

/-!
# The duration simplex and the complex tube

For a finite list of intervals the imaginary durations are positive
and their sum is less than a prescribed budget. Only analyticity on
complex lines is used. The reverse implication uses a ray through
each positive duration vector. The forward implication uses a line
whose real direction is the desired signed duration vector.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {J ι : Type*} [Fintype J] {l : Filter ι}
  {F : ι → (J → ℂ) → ℂ} {B L : ℝ} {u t : J → ℝ}

def durations (J : Type*) [Fintype J] (B : ℝ) : Set (J → ℝ) :=
  {u | (∀ j, 0 < u j) ∧ (∑ j, u j) < B}

def depth (v : J → ℂ) (j : J) : ℝ := -(v j).im

def budget (J : Type*) [Fintype J] (B : ℝ) : Set (J → ℂ) :=
  {v | (∀ j, 0 ≤ depth v j) ∧ (∑ j, depth v j) ≤ B}

def actual (t : J → ℝ) (j : J) : ℂ := t j

def imaginary (u : J → ℝ) (j : J) : ℂ := down (u j)

def along (a b : J → ℂ) (z : ℂ) (j : J) := a j + z*b j

structure Tube (l : Filter ι) (F : ι → (J → ℂ) → ℂ) (B : ℝ) : Prop where
  positive : 0 < B
  entire : ∀ i a b, Differentiable ℂ (fun z => F i (along a b z))
  bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ z ∈ budget J B, ‖F i z‖ ≤ K

def Slice (l : Filter ι) (F : ι → (J → ℂ) → ℂ) (B : ℝ) : Prop :=
  ∀ u ∈ durations J B, Tendsto (fun i => F i (imaginary u)) l (𝓝 0)

def Window (l : Filter ι) (F : ι → (J → ℂ) → ℂ) (L : ℝ) : Prop :=
  ∀ t ∈ durations J L, Tendsto (fun i => F i (actual t)) l (𝓝 0)

theorem durations_open (J : Type*) [Fintype J] (B : ℝ) : IsOpen (durations J B) := by
  have hh : durations J B = (⋂ j, {u : J → ℝ | 0 < u j}) ∩ {u | (∑ j, u j) < B} := by
    ext u
    simp [durations]
  rw [hh]
  exact (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const
    (continuous_apply j))).inter (isOpen_lt (by fun_prop) continuous_const)

theorem duration_perturbation (hu : u ∈ durations J B) (t : J → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r → (fun j => u j + s*t j) ∈ durations J B := by
  have hc : Continuous (fun s : ℝ => fun j => u j + s*t j) := by fun_prop
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), (fun j => u j + s*t j) ∈ durations J B :=
    (hc.tendsto 0).eventually ((durations_open J B).mem_nhds (by simpa using hu))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨r,hr,fun s hh => hs (by simpa [Metric.mem_ball] using hh)⟩

theorem duration_ray_depth (hu : u ∈ durations J B) :
    ∃ d : ℝ, 1 < d ∧ ∀ z ∈ slab (-d) 0, along 0 (actual u) z ∈ budget J B := by
  have hp : ∀ᶠ d in 𝓝 (1:ℝ), d*(∑ j, u j) < B :=
    ((continuous_id.mul continuous_const).tendsto 1).eventually (gt_mem_nhds (by simpa using hu.2))
  obtain ⟨d,hd,hs⟩ := (eventually_mem_nhdsWithin.and
    (hp.filter_mono (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))).exists
  refine ⟨d,hd,fun z hz => ?_⟩
  have he (j : J) : depth (along 0 (actual u) z) j = -z.im * u j := by
    simp [depth,along,actual,mul_im]
  refine ⟨fun j => (he j).symm ▸ mul_nonneg (neg_nonneg.mpr hz.2) (hu.1 j).le,?_⟩
  simp only [he,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (neg_le.mp hz.1) (Finset.sum_nonneg
    (fun j _ => (hu.1 j).le))).trans hs.le

theorem duration_window (hu : u ∈ durations J B) (hL : 0 < L) {d : ℝ} (hd : 0 < d) :
    ∃ x r : ℝ, 0 < r ∧ r ≤ d ∧ ∀ y : ℝ, |y-x| ≤ r →
      (fun j => y*u j) ∈ durations J L := by
  have hp : ∀ᶠ y in 𝓝 (0:ℝ), y*(∑ j, u j) < L :=
    ((continuous_id.mul continuous_const).tendsto 0).eventually (gt_mem_nhds (by simpa using hL))
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hp
  let x := min a d / 2
  have hx : 0 < x := half_pos (lt_min ha hd)
  refine ⟨x,x/2,half_pos hx,by unfold x;linarith [min_le_right a d],fun y hy => ?_⟩
  have h₁ : 0 < y := by linarith [(abs_le.mp hy).1]
  have h₂ : |y| < a := by
    rw [abs_of_pos h₁]
    have ht := (abs_le.mp hy).2
    unfold x at ht
    linarith [min_le_left a d]
  refine ⟨fun j => mul_pos h₁ (hu.1 j),?_⟩
  rw [← Finset.mul_sum]
  exact hb (by simpa [Metric.mem_ball] using h₂)

theorem Tube.slice_of_window [l.NeBot] [l.IsCountablyGenerated] (h : Tube l F B)
    (hL : 0 < L) (hw : Window l F L) : Slice l F B := by
  intro u hu
  obtain ⟨d,hd,hs⟩ := duration_ray_depth hu
  obtain ⟨x,r,hr,hrd,ht⟩ := duration_window hu hL (one_pos.trans hd)
  obtain ⟨K,hK,hb⟩ := h.bound
  let H := fun i z => F i (along 0 (actual u) z)
  have he : along 0 (actual u) (down 1) = imaginary u := by
    ext1 j
    simp [along,actual,imaginary,down,mul_comm]
  simp only [← he]
  refine real_interval_strip (F := H) (x := x) (fun i => h.entire i _ _) hr hrd hK.le
    (hb.mono fun _ hi z hz => hi _ (hs z hz)) (fun y hy => ?_) ?_
  · have hq : along 0 (actual u) y = actual (fun j => y*u j) := by
      ext1 j
      simp [along,actual]
    exact (show Tendsto (fun i => F i (along 0 (actual u) y)) l (𝓝 0) by
      rw [hq];exact hw _ (ht _ hy))
  · change (down 1).im ∈ Ioo (-d) 0
    rw [down_im]
    exact ⟨neg_lt_neg hd,neg_lt_zero.mpr one_pos⟩

end Quench.Protocol
end
