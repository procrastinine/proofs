module

public import Quench.Protocol.ClockTest

/-!
# Mean square error on a changing set of experiments

The sampling weights need only have total mass one and retain a
positive amount of mass near every point of interest. Eventual
equicontinuity then turns vanishing mean square discrepancy into
agreement at every such point. Neither the number of measurements
nor the rate of refinement needs to be fixed.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι Y : Type*} {l : Filter ι}

structure Menu (ι Y : Type*) where
  index : ι → Type
  [finite : ∀ i, Fintype (index i)]
  point : ∀ i, index i → Y
  weight : ∀ i, index i → ℝ
  nonnegative : ∀ i j, 0 ≤ weight i j
  mass : ∀ i, ∑ j, weight i j = 1

attribute [instance] Menu.finite

namespace Menu

variable (M : Menu ι Y) {K : Set Y} {F : ι → Y → ℂ}

def meanSquare (F : ι → Y → ℂ) (i : ι) :=
  ∑ j, M.weight i j * ‖F i (M.point i j)‖^2

def Supported (K : Set Y) := ∀ i j, M.point i j ∈ K

theorem nonneg (F : ι → Y → ℂ) (i : ι) : 0 ≤ M.meanSquare F i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (M.nonnegative i j) (sq_nonneg _)

theorem mean_le {i : ι} {ε : ℝ} (h : ∀ j, ‖F i (M.point i j)‖^2 ≤ ε) :
    M.meanSquare F i ≤ ε := by
  refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (M.nonnegative i j))).trans_eq ?_
  rw [← Finset.sum_mul,M.mass,one_mul]

theorem mean_ge {i : ι} (s : Finset (M.index i)) {δ : ℝ}
    (h : ∀ j ∈ s, δ ≤ ‖F i (M.point i j)‖^2) :
    (∑ j ∈ s, M.weight i j) * δ ≤ M.meanSquare F i := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left (h j hj) (M.nonnegative i j))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => mul_nonneg (M.nonnegative i j) (sq_nonneg _))

variable [TopologicalSpace Y]

def Samples (l : Filter ι) (K : Set Y) :=
  ∀ x ∈ K, ∀ V ∈ 𝓝 x, ∃ c > (0:ℝ), ∀ᶠ i in l, ∃ s : Finset (M.index i),
    c ≤ ∑ j ∈ s, M.weight i j ∧ ∀ j ∈ s, M.point i j ∈ V

omit [TopologicalSpace Y] in
theorem mean_of_uniform (hs : M.Supported K)
    (h : TendstoUniformlyOn F (fun _ => 0) l K) :
    Tendsto (M.meanSquare F) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (Real.sqrt_pos.mpr (half_pos hε))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (M.nonneg _ _)]
  refine lt_of_le_of_lt (M.mean_le ?_) (half_lt_self hε)
  intro j
  have hh := hi _ (hs i j)
  rw [dist_zero_left] at hh
  exact (Real.le_sqrt (norm_nonneg _) (half_pos hε).le).mp hh.le

theorem mean_of_local (hk : IsCompact K) (hs : M.Supported K)
    (h : TendstoLocallyUniformly F (fun _ => 0) l) :
    Tendsto (M.meanSquare F) l (𝓝 0) :=
  M.mean_of_uniform hs ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    h.tendstoLocallyUniformlyOn)

theorem pointwise_of_mean (hs : M.Samples l K) (hf : Stable l F)
    (h : Tendsto (M.meanSquare F) l (𝓝 0)) (x : Y) (hx : x ∈ K) :
    Tendsto (fun i => F i x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V,hV,hv⟩ := hf x _ (half_pos hε)
  obtain ⟨c,hc,hm⟩ := hs x hx V hV
  filter_upwards [hv,hm,h.eventually_lt_const (show 0 < c*(ε/2)^2 by positivity)]
    with i hi hj he
  obtain ⟨s,h₁,h₂⟩ := hj
  rw [dist_zero_right]
  by_contra! h'
  apply he.not_ge
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans (M.mean_ge s ?_)
  intro j hj
  refine pow_le_pow_left₀ (half_pos hε).le ?_ 2
  have ht := norm_le_norm_sub_add (F i x) (F i (M.point i j))
  rw [norm_sub_rev] at ht
  linarith [hi _ (h₂ j hj)]

theorem pointwise_of_points {ζ : Type*} {d : Filter ι} {l : Filter ζ} {F : ζ → Y → ℂ}
    (hs : M.Samples d K) (hf : Stable l F)
    (h : ∀ i j, Tendsto (fun k => F k (M.point i j)) l (𝓝 0)) [d.NeBot]
    (x : Y) (hx : x ∈ K) : Tendsto (fun i => F i x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V,hV,hv⟩ := hf x _ (half_pos hε)
  obtain ⟨c,hc,hm⟩ := hs x hx V hV
  obtain ⟨i,s,h₁,h₂⟩ := hm.exists
  obtain ⟨j,hj⟩ : s.Nonempty := Finset.nonempty_of_ne_empty
    (fun he => hc.not_ge (by simpa [he] using h₁))
  filter_upwards [hv,Metric.tendsto_nhds.mp (h i j) _ (half_pos hε)] with k hk ht
  rw [dist_zero_right] at ht ⊢
  have hh := norm_le_norm_sub_add (F k x) (F k (M.point i j))
  rw [norm_sub_rev] at hh
  linarith [hk _ (h₂ j hj)]

end Menu

end Quench.Protocol
end
