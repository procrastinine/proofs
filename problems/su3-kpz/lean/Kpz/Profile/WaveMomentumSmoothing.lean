module

public import Kpz.Profile.WaveMomentumStrip

/-!
# Comparison of the two smoothing kernels

The observations at different offsets use the same two imaginary parts
of the Poisson exponent. The real part tends to zero on bounded momentum
bands by the one-plane estimate and the support of the weights.
Consequently it remains to control the two scalar smoothing errors.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace X]
    {D : Cut Ω} {d x t B L : ℝ} {H : Data D d} {Ψ : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ × ℝ → ℝ} {F : Ω → ι → ℝ × ℝ → ℂ}

lemma LocalError.add {u v : ℝ → Ω → ℝ} (hu : LocalError D u) (hv : LocalError D v) :
    LocalError D (fun e y => u e y + v e y) := by
  intro M hm δ hδ
  filter_upwards [hu M hm _ (half_pos hδ),hv M hm _ (half_pos hδ)] with e h₁ h₂
  obtain ⟨A,hi,ha,hA,h₃⟩ := h₁
  obtain ⟨B,hj,hb,hB,h₄⟩ := h₂
  refine ⟨fun y => A y+B y,hi.add hj,fun y => add_nonneg (ha y) (hb y),
    fun y hy => add_le_add (hA y hy) (hB y hy),?_⟩
  rw [integral_add hi hj]
  linarith

lemma LocalError.weighted {u v : ℝ → Ω → ℝ}
    (hu : LocalError D (fun e y => |u e y-v e y|)) (x : ℝ) :
    LocalError D (fun e y => |x*u e y-x*v e y|) := by
  intro M hm δ hδ
  have hx : 0 < 1+|x| := by positivity
  filter_upwards [hu M hm _ (div_pos hδ hx)] with e h
  obtain ⟨E,hi,hn,hE,hb⟩ := h
  refine ⟨fun y => (1+|x|)*E y,hi.const_mul _,fun y => mul_nonneg hx.le (hn y),?_,?_⟩
  · intro y hy
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hE y hy) (abs_nonneg _) hx.le
  rw [integral_const_mul]
  exact (lt_div_iff₀' hx).mp hb

/-- The two real weights will later be the momentum kernel and its
negative rapidity derivative. -/
def coordinate (f : ℝ → ℝ × ℝ → ℝ) (F : Ω → ι → ℝ × ℝ → ℂ) (e : ℝ) (y : Ω) :=
  meanPhase (volume.prod volume) (f e) (F y)

def damping (f g : ℝ → ℝ × ℝ → ℝ) (F : Ω → ι → ℝ × ℝ → ℂ) (x e t : ℝ) (y : Ω) :=
  attenuation (volume.prod volume) (fun z => -x*f e z+t*g e z) (F y)

/-- Only the loss of the real part for a single label occurs. -/
def Gram (D : Cut Ω) (F : Ω → ι → ℝ × ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ i z, z.1 ∈ Ioc (0:ℝ) 1 →
    IntegrableOn (fun y => 1-(F y i z).re) (annulus D K) D.ν ∧
      (∫ y in annulus D K, 1-(F y i z).re ∂D.ν) ≤ L*K*rowSize z

lemma damping_annular [SFinite D.ν] (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hp : ∀ᶠ e : ℝ in 𝓝[>] 0, StripPair e B (f e) (g e))
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hr : Gram D F L) (x t : ℝ) :
    Annular D (fun e y => damping f g F x e t y) := by
  constructor
  · filter_upwards [hp] with e he
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    have hw : Measurable (fun z : Ω × (ℝ × ℝ) => -x*f e z.2 + t*g e z.2) :=
      ((he.first.const_mul (-x)).add (he.second.const_mul t)).comp measurable_snd
    have hv : Measurable (fun z : Ω × (ℝ × ℝ) =>
        |-x*f e z.2+t*g e z.2| * (1-(F z.1 i z.2).re)) :=
      (continuous_abs.measurable.comp hw).mul (measurable_const.sub (Complex.continuous_re.measurable.comp (hm i)))
    exact hv.stronglyMeasurable.integral_prod_right'.measurable
  intro M _
  refine ⟨(Fintype.card ι:ℝ)*L*(32*(|x|+|t|)*B),1,1,by positivity,zero_lt_one,zero_lt_one,?_⟩
  filter_upwards [hp,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with e he he'
  intro K hK
  have hk : 0 < K := hK.1
  have hz (i : ι) (z : ℝ × ℝ) (h : z.1 ∈ Icc e (2*e)) :=
    hr K hk i z ⟨he.positive.trans_le h.1,by linarith [h.2]⟩
  obtain ⟨hi,hb⟩ := he.loss (mul_nonneg hL hk.le) hm hu hz x t
  have hn (y : Ω) : 0 ≤ damping f g F x e t y := by
    apply Finset.sum_nonneg
    intro i _
    exact integral_nonneg fun z => mul_nonneg (abs_nonneg _)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hu y i z)))
  refine ⟨hi,?_⟩
  simp only [abs_of_nonneg (hn _),rpow_one]
  exact hb.trans_eq (by ring)

theorem Green.of_signed (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hp : ∀ᶠ e : ℝ in 𝓝[>] 0, StripPair e B (f e) (g e))
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hr : Gram D F L)
    (hd : Measurable (D.p 0)) (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (h₀ : LocalError D (fun e y => |coordinate f F e y-D.p 0 y|))
    (h₁ : LocalError D (fun e y => |coordinate g F e y-H.r e 0 y|))
    (hs : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ e : ℝ in 𝓝[>] 0,
      Nonempty (Lists X D (damping f g F x e t) (fun y => x*coordinate f F e y)
        (fun y => t*coordinate g F e y) (Ψ e (-x) t))) :
    Nonempty (H.Green Ψ x) := by
  let _ := H.finite
  refine Green.of_lists (P := coordinate f F) (T := coordinate g F) (A := damping f g F x) ?_ hs
  intro t _
  have ha := (damping_annular hB hL hp hm hu hr x t).localError hd hz
  exact (ha.add (h₀.weighted x)).add (h₁.weighted t)

end Kpz.Profile.UniformColour.Certificate.Clock.Data
