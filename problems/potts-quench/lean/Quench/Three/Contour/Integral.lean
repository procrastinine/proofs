module

public import Quench.Three.Contour.Box

/-!
# Evaluation on a horizontal segment

A primitive in the additive quotient can be computed by ordinary
integration along a segment whenever the derivative is holomorphic
there. The orientation here is from left to right.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open HarmonicBox

def across (t : ℂ) (g : ℂ → ℂ) := ∫ x : ℝ in -(1/2)..0, g (x+t)

def halfSegment (t : ℂ) := box (-(1/2)) 0 t.im t.im

def fullSegment (t : ℂ) := box (-(1/2)) (1/2) t.im t.im

variable {t z : ℂ}

theorem half_mem (ht : t.re = 0) : t ∈ halfSegment t := by norm_num [halfSegment,box,ht]

theorem half_start (ht : t.re = 0) : t-1/2 ∈ halfSegment t := by
  norm_num [halfSegment,box,ht]

theorem half_sub (t : ℂ) : halfSegment t ⊆ fullSegment t := by
  rintro _ ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁,h₂.trans (by norm_num),h₃,h₄⟩

theorem half_shift (h : z ∈ halfSegment t) : z+1/2 ∈ fullSegment t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp [fullSegment,box,h₃,h₄]
  constructor <;> linarith

theorem integrate {F : ℂ → Cylinder} {g : ℂ → ℂ} (ht : t.re = 0)
    (h : ∀ z ∈ halfSegment t, ∀ᶠ w in 𝓝 z, HasLocalDeriv F (g w) w ∧ DifferentiableAt ℂ g w) :
    F t - F (t-1/2) = res (across t g) := by
  obtain ⟨U,V,hu,_,_,hk,hs,hv⟩ := HarmonicBox.expand (by norm_num) le_rfl h
  have hz := hk (half_mem ht)
  have hw := hk (half_start ht)
  have hd : DifferentiableOn ℂ g U := fun _ hx => (hv _ (hs hx)).2.differentiableWithinAt
  have he (z : ℂ) (ha : z ∈ U) : HasLocalDeriv
      (fun w => F w - res (wedgeIntegral (t-1/2) w g)) 0 z := by
    have hm := (hv _ (hs ha)).1.sub (HasLocalDeriv.of_deriv (hu.wedge_deriv hd hw ha))
    rw [sub_self] at hm
    exact hm
  have hc := local_constant hu.opens hu.convex.isPreconnected he hz hw
  have hg : wedgeIntegral (t-1/2) t g = across t g := by
    have hi : (t.im : ℂ)*I = t := by simpa [ht] using t.re_add_im
    simp [wedgeIntegral,across,ht,hi]
  rw [hg,show wedgeIntegral (t-1/2) (t-1/2) g = 0 by simp [wedgeIntegral],
    map_zero,sub_zero] at hc
  rw [← hc]
  abel

end Quench.Potts.Contour
end
