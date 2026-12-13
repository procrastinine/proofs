import Kpz.Profile.ScatterSpectrum
import Kpz.Profile.ScatterTranslate

/-!
# Translation estimate for arbitrary unitary rotations

A unitary acts by a scalar on each of its spectral planes. The bound
for an entire circle can be applied on every such plane, since it allows
an arbitrary orthogonal projection as generator.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {f : (α → Plane d) → ℝ} {k : α} {V : ℝ}

private lemma CircleBound.partial (hν : Invariant ν) (hf : Continuous f) (hV : 0 ≤ V)
    (h : CircleBound f k V) (u : unitaryGroup d ℂ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, z ∈ spectrum ℂ u.val) :
    ∃ v : unitaryGroup d ℂ,
      v.val = cfc (fun z : ℂ => if z ∈ S then z else 1) u.val ∧
      translation ν f k v ≤ (S.card : ℝ) * (V * (π * ‖u.val - 1‖)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, ?_⟩
    · simpa using (cfc_one ℂ u.val).symm
    · simp [translation_one]
  | @insert z S hz ih =>
    have hz' := hs z (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, ht⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    let w := turnAngle (eigenPlane u z) z.arg
    refine ⟨w * v, ?_, ?_⟩
    · change angular (eigenPlane u z) z.arg * v.val = _
      have hc (g : ℂ → ℂ) := u.val.finite_spectrum.continuousOn g
      rw [angular_spectral u hz', hv, ← cfc_mul _ _ u.val (hc _) (hc _)]
      apply cfc_congr
      intro t _
      by_cases he : t = z
      · subst t
        simp [hz]
      simp [he]
    · have hw : translation ν f k w ≤ V * (π * ‖u.val - 1‖) :=
        (h.angle hν hf hV _ (Complex.abs_arg_le_pi _)).trans
          (mul_le_mul_of_nonneg_left (spectral_arg u hz').2 hV)
      rw [Finset.card_insert_of_notMem hz, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (translation_mul hν hf k w v).trans (add_le_add hw ht)

theorem CircleBound.unitary (hν : Invariant ν) (hf : Continuous f) (hV : 0 ≤ V)
    (h : CircleBound f k V) (u : unitaryGroup d ℂ) :
    translation ν f k u ≤ ((Fintype.card d : ℝ) * V * π) * ‖u.val - 1‖ := by
  obtain ⟨v, hv, ht⟩ := h.partial hν hf hV u u.val.finite_spectrum.toFinset (by simp)
  have he : v = u := by
    apply Subtype.ext
    refine hv.trans ((cfc_congr ?_).trans (cfc_id' ℂ u.val))
    intro z hz
    simp [hz]
  subst v
  rw [mul_assoc, mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (spectrum_card u)) (by positivity))

end Kpz.Profile.Scatter
