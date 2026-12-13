module

public import Quench.Three.Fusion.Endpoint
public import Quench.Three.Fusion.FarLogs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Vanishing of the contour correction at large height

After integration by parts, every summand is the product of a
logarithm of at most quadratic growth and a derivative decaying
faster than the reciprocal of this weight. The bound is uniform in
the horizontal coordinate.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

open Set MeasureTheory HarmonicBox

structure Far (L : Level n) (β : Bulk ell) : Prop where
  u : D.u = driveLog n
  b : QuadraticGrowth D.b
  a : WeightedDecay (deriv D.a)
  c : QuadraticGrowth D.c
  reads : ∀ᶠ w in upper, w ∈ strip → D.Reads L β w

variable {D}

theorem Far.along (h : D.Far L β) :
    ∀ᶠ y in atTop, D.Along L β (Factor.point y) := by
  obtain ⟨r,hr⟩ := upper_iff.mp h.reads
  filter_upwards [eventually_ge_atTop r] with y hy
  refine ⟨?_,by rw [h.u,driveLog_balance]⟩
  intro z hz
  have hs : y ≤ z.im := by simpa using hz.2.2.1
  exact hr z (hy.trans hs) (in_strip hz)

variable {ι : Type*} {l : Filter ι} {f : ι → ℂ}

theorem skew_zero {a b : ℂ → ℂ} (ha : WeightedDecay (deriv a)) (hb : QuadraticGrowth b)
    (hf : Tendsto f l upper)
    (hs : ∀ᶠ i in l, f i ∈ strip ∧ f i+1/2 ∈ strip) :
    Tendsto (fun i => skew a b (f i)) l (𝓝 0) := by
  have hg := upper_shift hf (1/2)
  have h₁ := hb.times_decay ha hg hf (hs.mono fun i hi => ⟨by simp,hi.1⟩)
  have h₂ := hb.times_decay ha hf hg (hs.mono fun i hi => ⟨by simp,hi.2⟩)
  rw [← sub_zero (0:ℂ)]
  exact (h₁.sub h₂).congr fun i => by rw [skew,mul_comm (b (f i+1/2))]

theorem Far.flux_zero (h : D.Far L β) (hf : Tendsto f l upper)
    (hs : ∀ᶠ i in l, f i ∈ strip ∧ f i+1/2 ∈ strip) :
    Tendsto (fun i => D.flux (f i)) l (𝓝 0) := by
  have hu : WeightedDecay (deriv D.u) := h.u.symm ▸ (driveLog_atInfinity n).deriv_decay
  rw [← add_zero (0:ℂ)]
  exact (skew_zero hu h.b hf hs).add (skew_zero h.a h.c hf hs)

theorem Far.integral (h : D.Far L β) :
    Tendsto (fun y : ℝ => across (Factor.point y) D.flux) atTop (𝓝 0) := by
  let F := fun (y x : ℝ) => D.flux (x+Factor.point y)
  let T := Set.uIcc (-(1/2 : ℝ)) 0
  let f := fun x : ℝ × ℝ => (x.2:ℂ) + Factor.point x.1
  have hf : Tendsto f (atTop ×ˢ 𝓟 T) upper := by
    rw [upper,tendsto_comap_iff]
    simpa [f,Function.comp_def] using (tendsto_fst (f := (atTop : Filter ℝ)) (g := 𝓟 T))
  have hs : ∀ᶠ x in (atTop ×ˢ 𝓟 T : Filter (ℝ × ℝ)), f x ∈ strip ∧ f x + 1/2 ∈ strip := by
    rw [eventually_prod_principal_iff]
    refine Eventually.of_forall fun y x hx => ?_
    rw [show T = Set.Icc (-(1/2)) 0 from Set.uIcc_of_le (by norm_num)] at hx
    have hm : f (y,x) ∈ halfSegment (Factor.point y) := by
      simp [f,halfSegment,box,-one_div,hx.1,hx.2]
    exact ⟨in_strip (half_sub _ hm),in_strip (half_shift hm)⟩
  have ht : TendstoUniformlyOn F 0 atTop T := by
    rw [tendstoUniformlyOn_iff_tendsto]
    exact Uniform.tendsto_nhds_right.mp (h.flux_zero hf hs)
  exact TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero (μ := volume) ht

end Frame

end Quench.Potts.Three.Spectral
end
