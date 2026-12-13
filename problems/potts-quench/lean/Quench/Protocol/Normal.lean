module

public import Quench.Response.Reflection
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Comparing holomorphic families along an arbitrary filter

Cauchy estimates upgrade pointwise convergence to local uniform
convergence. Every finer ultrafilter has a pointwise limit, which is
then holomorphic. Uniqueness on a set with an interior accumulation
point gives convergence on the whole domain. A filter allows direct
comparison of two sequences as well as convergence of a single one.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Metric

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {U : Set ℂ}
    {f : ℂ → ℂ} {z w : ℂ} {r K : ℝ}

def LocalBound (l : Filter ι) (F : ι → ℂ → ℂ) (U : Set ℂ) :=
  ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ i in l, ∀ w ∈ ball z (2*r), ‖F i w‖ ≤ K

theorem LocalBound.of_bounded (hU : IsOpen U) (hK : 0 < K)
    (h : ∀ᶠ i in l, ∀ z ∈ U, ‖F i z‖ ≤ K) : LocalBound l F U := by
  intro z hz
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  refine ⟨r/2,half_pos hr,K,hK,h.mono fun i hi w hw => hi w (hs ?_)⟩
  simpa only [show 2*(r/2) = r by ring] using hw

theorem LocalBound.mono {g : Filter ι} (h : LocalBound l F U) (hg : g ≤ l) :
    LocalBound g F U := by
  intro z hz
  obtain ⟨r,hr,K,hK,hf⟩ := h z hz
  exact ⟨r,hr,K,hK,hf.filter_mono hg⟩

theorem disk_lipschitz_on (hf : DifferentiableOn ℂ f (ball z (2*r))) (hr : 0 < r)
    (h : ∀ v ∈ ball z (2*r), ‖f v‖ ≤ K) (hw : w ∈ ball z r) :
    dist (f w) (f z) ≤ K/r * dist w z := by
  rw [dist_eq_norm,dist_eq_norm]
  have hs : ball z r ⊆ ball z (2*r) := ball_subset_ball (by linarith)
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ h => hf.differentiableAt (isOpen_ball.mem_nhds (hs h)))
    (fun v hv => ?_) (convex_ball z r) (mem_ball_self hr) hw
  have hc : closedBall v r ⊆ ball z (2*r) := by
    intro q hq
    exact mem_ball.mpr ((dist_triangle q v z).trans_lt
      (by linarith [mem_ball.mp hv, mem_closedBall.mp hq]))
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.diffContOnCl_ball hc)
    (fun q hq => h q (hc (sphere_subset_closedBall hq)))

theorem disk_lipschitz (hf : Differentiable ℂ f) (hr : 0 < r)
    (h : ∀ v ∈ ball z (2*r), ‖f v‖ ≤ K) (hw : w ∈ ball z r) :
    dist (f w) (f z) ≤ K/r * dist w z :=
  disk_lipschitz_on hf.differentiableOn hr h hw

theorem LocalBound.uniform_of_disks [l.NeBot] (h : LocalBound l F U)
    (hd : ∀ z ∈ U, ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball z s))
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨a,ha,K,hK,H⟩ := h z hz
  obtain ⟨s,hs,hd⟩ := hd z hz
  let r := min a (s/2)
  have hr : 0 < r := lt_min ha (half_pos hs)
  have hr₁ : 2*r ≤ 2*a := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hr₂ : 2*r ≤ s := by linarith [show r ≤ s/2 from min_le_right _ _]
  have hf : ∀ᶠ i in l, ∀ w ∈ ball z r,
      dist (F i w) (F i z) ≤ K/r * dist w z := by
    filter_upwards [H,hd] with i hi hi' w hw
    exact disk_lipschitz_on (hi'.mono (ball_subset_ball hr₂)) hr
      (fun _ h => hi _ (ball_subset_ball hr₁ h)) hw
  let δ := min r (ε/3/(K/r))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨ball z δ ∩ U,Metric.mem_nhdsWithin_iff.mpr ⟨δ,hδ,Subset.rfl⟩,?_⟩
  filter_upwards [hf,(ht _ hz).eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))]
    with i hi ht'
  intro y hy
  have hw := lt_min_iff.mp (mem_ball.mp hy.1)
  have hh : ∀ᶠ j in l, dist (F j y) (F j z) ≤ ε/3 := by
    filter_upwards [hf] with j hj
    exact (hj _ (mem_ball.mpr hw.1)).trans
      ((lt_div_iff₀' (by positivity)).mp hw.2).le
  have hg := le_of_tendsto ((ht y hy.2).dist (ht z hz)) hh
  have hk := hi _ (mem_ball.mpr hw.1)
  have hm : K/r * dist y z < ε/3 := (lt_div_iff₀' (by positivity)).mp hw.2
  have hn := mem_ball.mp ht'
  exact (dist_triangle (f y) (f z) (F i y)).trans_lt (by
    linarith [dist_triangle (F i y) (F i z) (f z),dist_comm (f z) (F i y)])

theorem LocalBound.uniformOn [l.NeBot] (h : LocalBound l F U) (hu : IsOpen U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U := by
  refine h.uniform_of_disks ?_ ht
  intro z hz
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hz)
  exact ⟨s,hs,hd.mono fun _ h => h.mono hsub⟩

theorem LocalBound.uniform [l.NeBot] (h : LocalBound l F U)
    (hd : ∀ i, Differentiable ℂ (F i)) (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U :=
  h.uniform_of_disks (fun _ _ => ⟨1,one_pos,.of_forall fun i => (hd i).differentiableOn⟩) ht

theorem LocalBound.exists_limit {p : Ultrafilter ι} (h : LocalBound p F U) :
    ∃ g : ℂ → ℂ, ∀ z ∈ U, Tendsto (fun i => F i z) p (𝓝 (g z)) := by
  classical
  have he (z : ℂ) : ∃ w : ℂ, z ∈ U → Tendsto (fun i => F i z) p (𝓝 w) := by
    by_cases hz : z ∈ U
    · obtain ⟨r,hr,K,_,hf⟩ := h z hz
      have hu : (↑(p.map (fun i => F i z)) : Filter ℂ) ≤ 𝓟 (closedBall 0 K) := by
        rw [Ultrafilter.coe_map,le_principal_iff]
        exact hf.mono fun i hi => mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact hi z (mem_ball_self (by positivity)))
      obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hu
      rw [Ultrafilter.coe_map] at hw
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hh => (hz hh).elim⟩
  choose g hg using he
  exact ⟨g,hg⟩

theorem LocalBound.continue_zero (h : LocalBound l F U)
    (hd : ∀ i, Differentiable ℂ (F i)) (hu : IsOpen U) (hc : IsPreconnected U)
    (hz : z ∈ U) (ht : ∃ᶠ w in 𝓝[≠] z, Tendsto (fun i => F i w) l (𝓝 0))
    (hw : w ∈ U) : Tendsto (fun i => F i w) l (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  have hh := h.mono hp
  obtain ⟨g,hg⟩ := hh.exists_limit
  have ha := ((hh.uniform hd hg).differentiableOn
    (.of_forall fun i => (hd i).differentiableOn) hu).analyticOnNhd hu
  have he : EqOn g (fun _ => 0) U := by
    refine ha.eqOn_of_preconnected_of_frequently_eq (fun _ _ => analyticAt_const) hc hz ?_
    refine (ht.and_eventually (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz))).mono
      fun y hy => tendsto_nhds_unique (hg y hy.2) (hy.1.mono_left hp)
  simpa only [show g w = 0 from he hw] using hg w hw

end Quench.Protocol
end
