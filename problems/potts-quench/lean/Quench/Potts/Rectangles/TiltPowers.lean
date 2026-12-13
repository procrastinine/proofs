module

public import Quench.Potts.Rectangles.TiltContinuity

/-!
# Uniform approximation of all the tilted eigenvalues on comparable scales
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

variable {ι : Type*} {f : Filter ι} {N M K : ι → ℕ} {ε : ℝ}

include D in
theorem Calibrated.tilt_powers (hn : Tendsto N f atTop) (ha : 0 < A)
    (hr : Tendsto (fun i => (K i:ℝ)/N i) f (𝓝 A)) (hw : |sinh (π*w)| ≤ 1/4)
    (he : 0 < ε) :
    ∀ᶠ i in f, ∀ L : RowLine C (finRotate (N i)),
      |(‖L.bare P (obliquePoint w)‖^2)^(K i) -
        exp (-A * (N i * L.tiltedRate P w))| ≤ ε := by
  obtain ⟨R,hR,h₀⟩ := tilt_cutoff ha he
  obtain ⟨δ,hδ,hd⟩ := tilt_scalars ha he hR
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hr.eventually hd,
    hn.eventually (D.oblique_window hw hR hδ),hr.eventually (le_mem_nhds (half_lt_self ha))] with i hi h₁ h₂ h₃
  intro L
  by_cases h : exp (-R/N i) ≤ ‖L.bare P (obliquePoint w)‖^2 ∨ N i*L.tiltedRate P w ≤ R
  · obtain ⟨hp,hx,hy⟩ := h₂ L h
    have h₄ := h₁ _ _ (D.tilted_floor L hi hw) hy hx
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),exp_nat_mul,exp_log hp] at h₄
    exact h₄
  push Not at h
  exact tilt_tail ha hR h₀ h₃ (sq_nonneg _) h.1.le h.2.le

end Quench.Potts
end
