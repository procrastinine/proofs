module

public import Kpz.Profile.WaveMomentumField

/-!
# From the compact source bounds to the static test

For each of the two smoothing errors the interior of the comparison
is tested on a finite family of disks. Outside the largest disk a
deterministic envelope suffices. The field estimate there follows from
the same one-plane inequality that controls the Poisson attenuation.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {D : Cut Ω} {d : ℕ} {B L x : ℝ} {H : Data D d} {Ψ : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ × ℝ → ℝ} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : ℝ → Ω → ℝ}

/-- The local input for comparing one strip coordinate with its disk
average. For the undifferentiated coordinate one may include the
remaining error of the disk average among the interior terms. -/
def WeakStrip (D : Cut Ω) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (u : ℝ → Ω → ℝ) : Prop :=
  (∀ᶠ e : ℝ in 𝓝[>] 0, AEStronglyMeasurable (u e) D.ν) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
    ∀ K R : ℝ, 0 < K → 4*e ≤ R → 2*R*√K ≤ 1 →
      ∃ (N : ℕ) (q : ℕ → Ω → ℝ) (ψ : ℝ × ℝ → ℝ), Exterior e R A ψ ∧
        (∀ᵐ y ∂D.ν.restrict (annulus D K), |u e y| ≤
          (∑ n ∈ Finset.range N, |q n y|) +
          |∫ z, ψ z * totalField F y z ∂volume.prod volume|) ∧
        ∀ n ∈ Finset.range N,
          let S := R*(1/2)^n
          IntegrableOn (q n) (annulus D K) D.ν ∧
            (∫ y in annulus D K, |q n y| ∂D.ν) ≤ A*(K*(S+S^2)*log (2*d/(S*√K)))

theorem WeakStrip.sources [SFinite D.ν] (h : WeakStrip D F u) (hd : 0 < d) (hl : 0 ≤ L)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hg : Gram D F L) :
    Sources D u d := by
  obtain ⟨hm',A,hA,h⟩ := h
  let C := 24*(1+L)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨hm',A+8*A*C,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with e he he' he''
  have h₀ : 0 < e := he'
  intro K R hK hR hR'
  have hr : 0 < R := by linarith only [hR,h₀]
  obtain ⟨N,q,ψ,hψ,hq,hb⟩ := he K R hK hR hR'
  have hw := hψ.bound hA hC h₀ hr (measurable_totalField hm)
    (fun z hz => hg.field hd hl hp hs hc hm hu hK z ⟨hz.1,hz.2.trans he''.le⟩)
  refine ⟨⟨N,q,(fun y => ∫ z, ψ z*totalField F y z ∂volume.prod volume),hq,?_,
    hw.1,hw.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))⟩⟩
  intro n hn S
  refine ⟨(hb n hn).1,(hb n hn).2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) ?_)⟩
  have h₁ : 0 < S := by unfold S; positivity
  have h₂ : S ≤ R := mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have h₃ : S*√K ≤ 2*d := by
    have h₄ : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hR',mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg K),h₄]
  exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr h₃))

theorem Green.of_sources (hd : 0 < d) (hB : 0 ≤ B) (hl : 0 ≤ L)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (hw : ∀ᶠ e : ℝ in 𝓝[>] 0, StripPair e B (f e) (g e))
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hg : Gram D F L)
    (h₀ : WeakStrip D F (fun e y => |coordinate f F e y-D.p 0 y|))
    (h₁ : WeakStrip D F (fun e y => |coordinate g F e y-H.r e 0 y|))
    (ht : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ e : ℝ in 𝓝[>] 0,
      Nonempty (Lists X D (damping f g F x e t) (fun y => x*coordinate f F e y)
        (fun y => t*coordinate g F e y) (Ψ e (-x) t))) :
    Nonempty (H.Green Ψ x) := by
  let _ := H.finite
  have hd' : 0 < (d:ℝ) := by positivity
  refine Green.of_signed hB hl hw hm hu hg (hp 0) hz ?_ ?_ ht
  · exact ((h₀.sources hd hl hp hs hc hm hu hg).annular hd').localError (hp 0) hz
  exact ((h₁.sources hd hl hp hs hc hm hu hg).annular hd').localError (hp 0) hz

end Kpz.Profile.UniformColour.Certificate.Clock.Data
