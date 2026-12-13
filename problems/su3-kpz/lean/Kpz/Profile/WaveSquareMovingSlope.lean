module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Divided differences with a moving center

Uniform convergence on compact sets controls the difference quotient
even when both evaluation points tend to the same point. Only the
last complex coordinate has to be holomorphic.
-/

@[expose] public section

noncomputable section

open Filter Set Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {f : ℂ → ℂ} {a b d : ℂ} {C : ℝ} {s : Set ℂ}

lemma slope_estimate (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s)
    (hd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hl : ∀ z ∈ s, ‖deriv f z - d‖ ≤ C) :
    ‖dslope f a b - d‖ ≤ C := by
  by_cases he : b = a
  · subst b
    rw [dslope_same]
    exact hl a ha
  let g := fun z => f z - z*d
  have hg (z) (hz : z ∈ s) : HasDerivAt g (deriv f z - d) z := by
    simpa only [g,Pi.sub_def,one_mul] using (hd z hz).hasDerivAt.sub ((hasDerivAt_id' z).mul_const d)
  have hu := hs.norm_image_sub_le_of_norm_deriv_le
    (f := g) (fun z hz => (hg z hz).differentiableAt)
    (fun z hz => (hg z hz).deriv.symm ▸ hl z hz) ha hb
  have he' : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply (mul_le_mul_iff_right₀ he').mp
  rw [← norm_mul,mul_sub,← smul_eq_mul,sub_smul_dslope]
  rw [show f b - f a - (b-a)*d = g b - g a by unfold g; ring,mul_comm ‖_‖]
  exact hu

variable {X : Type*} [TopologicalSpace X] {F : X → ℂ → ℂ}
  {a b : X → ℂ}

lemma joint_derivative (hs : IsOpen s)
    (hf : ∀ x, DifferentiableOn ℂ (F x) s)
    (hc : ∀ x z, z ∈ s → ContinuousAt (Function.uncurry F) (x,z))
    (x : X) (z : ℂ) (hz : z ∈ s) :
    ContinuousAt (Function.uncurry (deriv ∘ F)) (x,z) := by
  have ht : TendstoLocallyUniformlyOn (fun p : X × ℂ => F p.1) (F x) (𝓝 (x,z)) s := by
    rw [hs.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro w hw
    rw [← nhds_prod_eq]
    refine Tendsto.mono_right ?_ (nhds_le_uniformity (F x w))
    have he : Continuous (fun p : (X × ℂ) × ℂ => (p.1.1,p.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    exact (((hf x).continuousOn.continuousAt (hs.mem_nhds hw)).comp
      continuousAt_snd).prodMk_nhds ((hc x w hw).tendsto.comp (he.tendsto ((x,z),w)))
  have hd := ht.deriv (.of_forall fun p => hf p.1) hs
  exact hd.tendsto_comp ((((hf x).analyticOnNhd hs z hz).deriv.continuousAt).continuousWithinAt)
    hz (g := Prod.snd) ((continuous_snd.tendsto (x,z)).mono_right
      fun _ h => nhds_of_nhdsWithin_of_nhds (hs.mem_nhds hz) h)

theorem moving_slope (hs : IsOpen s)
    (hf : ∀ x, DifferentiableOn ℂ (F x) s)
    (hc : ∀ x z, z ∈ s → ContinuousAt (Function.uncurry F) (x,z))
    (ha : Continuous a) (hb : Continuous b) (ha' : ∀ x, a x ∈ s) (hb' : ∀ x, b x ∈ s) :
    Continuous (fun x => dslope (F x) (a x) (b x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases he : b x = a x
  · rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have h₀ := (joint_derivative hs hf hc x _ (ha' x)).eventually
      (ball_mem_nhds _ (half_pos hε))
    rw [Filter.Eventually,nhds_prod_eq] at h₀
    obtain ⟨U,hU,V,hV,hu⟩ := mem_prod_iff.mp h₀
    obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hs.mem_nhds (ha' x)))
    have ha₀ := ha.continuousAt (x := x) (ball_mem_nhds _ hr)
    have hb₀ := hb.continuousAt (x := x)
      (show ball (a x) r ∈ 𝓝 (b x) by rw [he]; exact ball_mem_nhds _ hr)
    filter_upwards [hU,ha₀,hb₀] with y hy ha₁ hb₁
    rw [dist_eq_norm_sub,he,dslope_same]
    refine lt_of_le_of_lt (slope_estimate (convex_ball (a x) r) ha₁ hb₁
      (fun z hz => (hf y).differentiableAt (hs.mem_nhds (hv hz).2)) ?_) (half_lt_self hε)
    intro z hz
    have h := mem_ball.mp (hu (a := (y,z)) ⟨hy,(hv hz).1⟩)
    rw [dist_eq_norm_sub] at h
    exact h.le
  have hd : ∀ᶠ y in 𝓝 x, b y ≠ a y := by
    have ht := (hb.continuousAt.sub ha.continuousAt).eventually_ne (sub_ne_zero.mpr he)
    exact ht.mono fun y hy => sub_ne_zero.mp hy
  have hA : ContinuousAt (fun y => F y (a y)) x :=
    (hc x (a x) (ha' x)).tendsto.comp ((continuous_id.prodMk ha).tendsto x)
  have hB : ContinuousAt (fun y => F y (b y)) x :=
    (hc x (b x) (hb' x)).tendsto.comp ((continuous_id.prodMk hb).tendsto x)
  have hu : ContinuousAt (fun y => slope (F y) (a y) (b y)) x := by
    simp only [slope_def_module,smul_eq_mul]
    exact ((hb.continuousAt.sub ha.continuousAt).inv₀ (sub_ne_zero.mpr he)).mul (hB.sub hA)
  exact hu.congr (hd.mono fun y hy => (dslope_of_ne _ hy).symm)

end Kpz.Profile.UniformColour.Certificate.Square.Disk
