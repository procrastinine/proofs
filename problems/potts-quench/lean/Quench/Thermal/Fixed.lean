module

public import Quench.Thermal.Angle

/-!
# Uniqueness of the normalized equilibrium profile

The spatial half-turn relation and continuation through the central
strip force a common radial shape. Angular analyticity then forces the
same amplitude at all angles. A single mass condition fixes its value.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

variable {f : ℝ → ℝ} {x b : ℝ} {C : ℝ → ℝ → ℝ} {V : ℝ → ℂ → ℂ}

theorem AngularStrip.constant (h : AngularStrip f) (hx : 0 < x) (hx' : x < 1)
    (hc : Continuous f) (hs : ∀ t, f (2*π-t) = f t)
    (hp : ∀ t ∈ Ioo 0 π, angular x f (t+π) = angular x f t) :
    ∃ a : ℝ, ∀ θ ∈ Ioo 0 π, angular x f θ = a := by
  obtain ⟨A,ha,he,hb⟩ := h
  let g (t : ℝ) := angular x f ((π+t)/2)
  have hg : Continuous g := by
    have hd : Continuous (angular x f) := hc.mul
      ((show Continuous (fun θ => 2*(Real.cosh 1-Real.cos θ)) by fun_prop).rpow_const
        (fun θ => Or.inl (cylinder_gap one_pos θ).ne'))
    exact hd.comp (show Continuous (fun t : ℝ => (π+t)/2) by fun_prop)
  have hs' (t) : g (2*π-t) = g t := by
    unfold g angular
    rw [show (π+(2*π-t))/2 = 2*π-(π+t)/2 by ring,hs,Real.cos_two_pi_sub]
  have he' (t) (ht : t ∈ Ioc 0 (2*π)) : (angularBranch x A ∘ halfAngle) t = (g t:ℂ) := by
    rw [Function.comp_apply,halfAngle_real,angular_real x he _
      ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩]
  obtain ⟨a,ha⟩ := (angular_loop hx hx' ha he hb hp).constant hg hs' he'
  refine ⟨a,fun θ hθ => ?_⟩
  have h₁ (s : ℝ) (hs : s ∈ Ioc (π/2) (3*π/2)) : angular x f s = a := by
    have h := ha (2*s-π) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa only [g,show (π+(2*s-π))/2 = s by ring] using h
  rcases lt_or_ge (π/2) θ with h|h
  · exact h₁ θ ⟨h,by linarith [hθ.2,Real.pi_pos]⟩
  · rw [← hp _ hθ]
    exact h₁ _ ⟨by linarith [hθ.1,Real.pi_pos],by linarith⟩

def Represents (V : ℝ → ℂ → ℂ) (C : ℝ → ℝ → ℝ) :=
  ∀ θ ∈ Ioo 0 (2*π), ∀ r : ℝ, 0 < r → V θ r = ↑(C r θ)

theorem Represents.radial_real (he : Represents V C) (x : ℝ)
    {θ r : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) (hr : 0 < r) :
    radial V x θ r = ↑(C r θ * (2*(Real.cosh r-Real.cos θ))^x) := by
  rw [radial,reflectRight,ofReal_re,ite_eq_left hr,ratio,he θ hθ r hr,
    inverseBranch_real x θ hr,ofReal_mul (C r θ)]

theorem Represents.angular (he : Represents V C) (x : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    radial V x θ (↑(1:ℝ)) = ↑(Thermal.angular x (C 1) θ) :=
  he.radial_real x hθ one_pos

theorem TransferData.angular_period (h : TransferData V x b) (hs : SpatialStrip V)
    (he : Represents V C) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x) :
    ∀ θ ∈ Ioo 0 π, angular x (C 1) (θ+π) = angular x (C 1) θ := by
  intro θ hθ
  have h₁ : (↑(1:ℝ):ℂ) ∈ offAxis := one_ne_zero (α := ℝ)
  have h₂ : θ+π ∈ Ioo 0 (2*π) :=
    ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩
  have h₃ : θ ∈ Ioo 0 (2*π) := ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
  have ht := (h.radialData hs hx hx' hb hθ).constant (translate_mem π h₁) h₁
  rw [h.radial_phase θ h₁,he.angular x h₂,he.angular x h₃] at ht
  exact ofReal_injective ht

theorem TransferData.factor (h : TransferData V x b) (hs : SpatialStrip V)
    (he : Represents V C) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x)
    (hc : RegularCylinder C) (ha : AngularStrip (C 1)) :
    ∃ a : ℝ, Agree C (fun r θ => a * cylinder x r θ) := by
  obtain ⟨a,ha⟩ := ha.constant hx hx' (hc.section_continuous one_ne_zero)
    (hc.temporal 1 one_ne_zero) (h.angular_period hs he hx hx' hb)
  have h₀ (r : ℝ) (hr : 0 < r) : EqOn (C r) (fun θ => a * cylinder x r θ) (Ioo 0 π) := by
    intro θ hθ
    have h₁ : (↑(1:ℝ):ℂ) ∈ offAxis := one_ne_zero (α := ℝ)
    have h₂ : (r:ℂ) ∈ offAxis := hr.ne'
    have h₃ : θ ∈ Ioo 0 (2*π) := ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩
    have ht := (h.radialData hs hx hx' hb hθ).constant h₂ h₁
    rw [he.radial_real x h₃ hr,he.angular x h₃,ha θ hθ,ofReal_inj] at ht
    have hp := cylinder_gap hr θ
    dsimp only
    rw [cylinder,Real.rpow_neg hp.le,← div_eq_mul_inv,eq_div_iff (Real.rpow_pos_of_pos hp _).ne']
    exact ht
  have h₁ (r : ℝ) (hr : 0 < r) : EqOn (C r) (fun θ => a * cylinder x r θ) (Icc 0 π) := by
    rw [← closure_Ioo Real.pi_pos.ne]
    exact (h₀ r hr).closure (hc.section_continuous hr.ne')
      (continuous_const.mul (cylinder_continuous x hr))
  refine ⟨a,fun r hr θ hθ => ?_⟩
  have h₂ : C |r| = C r := by
    rcases le_total r 0 with h|h
    · rw [abs_of_nonpos h,hc.spatial]
    · rw [abs_of_nonneg h]
  have h₃ := h₁ |r| (abs_pos.mpr hr)
  rw [h₂] at h₃
  simp only [cylinder_abs] at h₃
  rcases le_total θ π with h|h
  · exact h₃ ⟨hθ.1.le,h⟩
  · have ht := h₃ (show 2*π-θ ∈ Icc (0:ℝ) π from ⟨by linarith [hθ.2],by linarith⟩)
    simpa only [hc.temporal r hr,cylinder,Real.cos_two_pi_sub] using ht

theorem TransferData.fixed (h : TransferData V x b) (hs : SpatialStrip V)
    (he : Represents V C) (hx : 0 < x) (hx' : x < 1) (hb : b < 1+x)
    (hc : RegularCylinder C) (ha : AngularStrip (C 1)) (hn : sample C 0 0 = 1) :
    Agree C (normalized x) := by
  obtain ⟨a,hf⟩ := h.factor hs he hx hx' hb hc ha
  rw [hf.sample_eq] at hn
  have hh : a * intensity x = 1 := by
    simpa [sample,coefficient,integral_const_mul,cylinder_mass hx hx'] using hn
  have he : a = 1 / intensity x := (eq_div_iff (intensity_pos hx hx').ne').mpr hh
  intro r hr θ hθ
  rw [hf r hr hθ,he,normalized]
  ring

end Quench.Thermal
end
