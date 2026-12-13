module

public import Kpz.Profile.WaveSquareNesting

/-!
# The overlap of two flag intervals

The intervals need not be independent. Freeze the larger past plane and
the earlier future exclusions. In their common ambient space the first
interval is fixed, while the second rotates by the full unitary group.
This gives exactly the same overlap law as two independent planes there.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d a b j k r : ℕ}
  {P : Matrix (Fin d) (Fin a) ℂ} {Q : Matrix (Fin d) (Fin b) ℂ}
  {V : Matrix (Fin d) (Fin j) ℂ} {W : Matrix (Fin d) (Fin k) ℂ}
  {F : Matrix (Fin d) (Fin r) ℂ}

lemma pair_rotation (h : Complementary V F) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (hw : Wᴴ * W = 1) (hpq : plane Q * P = P) (hvw : plane W * V = V)
    (hja : j ≤ a) (hjb : j ≤ b) (hkb : k ≤ b) :
    ∀ᵐ G ∂haar d, Rotates (fun K => interval P V (G * rotateIn h.extra K))
      (fun K => interval Q W (G * rotateIn h.extra K)) (a-j) (b-k) (b-j) := by
  filter_upwards [interval_inside hp h.given hja,interval_inside hq h.given hjb,
    conditional_inside hq hw hkb _ (rotateIn_continuous h.extra)] with G hg ht hy
  obtain ⟨X,hX⟩ := hg
  obtain ⟨T,hT⟩ := ht
  have hr := room h hT
  refine ⟨rotateIn (subframe hT.unit hr),rotateIn_continuous _,?_⟩
  filter_upwards [hy] with K hK
  obtain ⟨Y,hY⟩ := hK
  have hT' : Inside Q ((G * rotateIn h.extra K).val * V) T := by
    rw [Submonoid.coe_mul,Matrix.mul_assoc,rotateIn_off _ _ h.ortho]
    exact hT
  refine ⟨T,X,Y,hT.unit,hX.unit,hY.unit,contained hT hX hpq,
    contained_exclusion hT' hY hvw,fun L => ⟨?_,?_⟩⟩
  · rw [unchanged h]
    exact hX.image
  rw [twist h.extra G hT.unit hr,interval_turn (rotateIn_preserves hT.past hT.unit L),
    plane_rotate]
  exact congrArg (fun A => (rotateIn hT.unit L).val * A * (rotateIn hT.unit L).valᴴ) hY.image

theorem pair_angle (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1)
    (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) (hpq : plane Q * P = P) (hvw : plane W * V = V)
    (hja : j ≤ a) (hkb : k ≤ b) (hab : a ≤ b) (hjk : j ≤ k) :
    IdentDistrib (fun G => ‖interval P V G * interval Q W G‖)
      (angle (show a-j ≤ b-j by omega) (show b-k ≤ b-j by omega) (fun A => ‖A‖))
      (haar d) (haar (b-j)) := by
  have hm := ((interval_measurable P V).mul (interval_measurable Q W)).norm
  obtain ⟨F,h⟩ := complete_frame hv
  apply condition_right hm (measurable_angle _ _ measurable_norm_entry)
    (rotateIn h.extra) (rotateIn_continuous _)
  filter_upwards [pair_rotation h hp hq hw hpq hvw hja (by omega) hkb] with G hG
  exact hG.forward _ _ (hm.comp
    (continuous_const.mul (rotateIn_continuous h.extra)).measurable)

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
