module

public import Quench.Three.Energy
public import Quench.Three.First
public import Quench.Three.Fusion.ChargedLower
public import Quench.Potts.Rectangles.TorusComparison

/-!
# From a charged excitation to a uniform thermal bound in the three-state chain
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

/-- Lower bound on the first nonzero energy on all sufficiently large
rings, in units of velocity divided by circumference. -/
def GapLower (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (l d : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ L : RowLine C (finRotate n),
    0 < L.gap (ringVacuum C n) l → d ≤ n*L.gap (ringVacuum C n) l

theorem GapLower.separated {δ d A : ℝ} (h : GapLower C l δ)
    (hv : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 A))
    (hd : A + 2*d < δ) : Separated C P d := by
  filter_upwards [h,hv.eventually (gt_mem_nhds (show A < δ-2*d by linarith))]
    with n hn hs
  intro _ L hl
  have h₁ := hn L hl
  rw [L.gap_eq _ P] at h₁
  linarith

namespace Three

open Spectral

theorem gap_lower {δ : ℝ} (hd : δ < 4*π/15) : GapLower Colour ell δ := by
  have h := charged_lower (N := id) (ringVacuum Colour) tendsto_id hd
  filter_upwards [h,eventually_gt_atTop 0] with n hh hn
  intro K hk
  obtain ⟨L,hc,_,_,hmin⟩ := charged_gap (ringVacuum Colour n) hn ell_pos.le ell_upper
  exact (hh L hc).trans (mul_le_mul_of_nonneg_left (hmin K hk) (Nat.cast_nonneg _))

theorem separated : Separated Colour normalization (π/30) :=
  (gap_lower (δ := π/4) (by linarith [pi_pos])).separated vacuum_limit (by linarith [pi_pos])

theorem torus : Nonempty (TorusBound Colour normalization) :=
  calibrated.torus (by positivity) (by linarith [pi_lt_four]) separated

/-- The bound includes multiplicities and both parities of the number of sites. -/
theorem bounded_heat : BoundedHeat Colour ell := by
  obtain ⟨H⟩ := torus
  exact H.bounded_heat calibrated

theorem thermal_bound (ha : 0 < a) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, ∀ β : ℝ, a*n ≤ β →
      trace (heat (finRotate n) (ringVacuum Colour n).energy β (C := Colour)) ≤ U := by
  have hv := velocity_pos ell_pos.le ell_upper
  obtain ⟨U,hu,h⟩ := bounded_heat _ (mul_pos hv ha)
  refine ⟨U,hu,fun n β hβ => ?_⟩
  have ht := h n (β * velocity ell) (by rw [mul_assoc,mul_comm β];gcongr)
  rwa [heatSize,mul_div_cancel_right₀ _ hv.ne'] at ht

end Three

end Quench.Potts
end
