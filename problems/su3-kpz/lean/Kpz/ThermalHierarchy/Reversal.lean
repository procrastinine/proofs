import Kpz.ThermalHierarchy.Drift

/-!
# Detecting an exceptional temperature by a reversal of drift

The comparison uses a single test with both signs of the exchange
coefficient. No compactification of the space of thermal parameters
or attainment of an extremal velocity is needed.
-/

noncomputable section
namespace Kpz.ThermalHierarchy

namespace CutPotential

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E → ℝ} {C : ℝ}
    (p : CutPotential M)
include p

lemma positive_zero {x : E} (hC : 0 < C) (hx : x ≠ 0)
    (h₀ : 0 < overlap M C x 0) :
    (∃ β : ℝ, overlap M C x β = 0) ↔ ∃ y, 0 < direction M y x := by
  rw [← p.positive_root_iff hC hx h₀]
  exact ⟨fun ⟨β,hβ⟩ => ⟨β,(p.cancellation hC hx hβ).2.2.1.mpr h₀,hβ⟩,
    fun ⟨β,_,hβ⟩ => ⟨β,hβ⟩⟩

theorem zero_iff {x : E} (hC : 0 < C) (hx : x ≠ 0) :
    (∃ β : ℝ, overlap M C x β = 0) ↔
      overlap M C x 0 = 0 ∨ ∃ y, 0 < overlap M C x 0 * direction M y x := by
  rcases lt_trichotomy 0 (overlap M C x 0) with h|h|h
  · rw [p.positive_zero hC hx h,or_iff_right h.ne']
    simp only [mul_pos_iff_of_pos_left h]
  · exact iff_of_true ⟨0,h.symm⟩ (.inl h.symm)
  · have he : (∃ β : ℝ, overlap M C x β = 0) ↔ ∃ β, overlap M C (-x) β = 0 := by
      constructor
      · rintro ⟨β,hβ⟩
        exact ⟨-β,by rw [p.reversal,hβ,neg_zero]⟩
      · rintro ⟨β,hβ⟩
        exact ⟨-β,by simpa [hβ] using p.reversal C (-x) β⟩
    have h' : 0 < overlap M C (-x) 0 := by
      simpa only [neg_zero,p.reversal] using (show 0 < overlap M C (-x) (-0) by
        rw [p.reversal]; exact neg_pos.mpr h)
    rw [he,p.positive_zero hC (neg_ne_zero.mpr hx) h',or_iff_right h.ne]
    refine exists_congr fun y => ?_
    rw [← neg_one_smul ℝ x,p.direction_smul,neg_one_mul,neg_pos]
    rw [← smul_eq_mul,smul_pos_iff_of_neg_left h]

end CutPotential

variable {M χ : Flows → ℝ} {C : ℝ} {u : Flows →ₗ[ℝ] (Flows → ℝ)}
    (D : Drift χ u) (S : Static M χ C) (R : Regular M)

include S R D in
theorem Drift.cancellation_iff (h : ℝ) (c : Flows) :
    (∃ β, overlap M C (h • axis 0 + shift c) β = 0) ↔
      h = 0 ∨ ∃ x, h * (h + u c x / χ x) < 0 := by
  let d := h • axis 0 + shift c
  have he : d 0 = h := by simp [d,shift_zero,axis]
  by_cases hh : h = 0
  · refine iff_of_true ⟨0,?_⟩ (.inl hh)
    rw [S.trace_overlap,he,hh,mul_zero]
  have hn : d ≠ 0 := fun hd => hh (he.symm.trans (by rw [hd]; rfl))
  rw [S.potential.zero_iff S.casimir hn,S.trace_overlap,he]
  have hp : 0 < 2 * χ 0 := mul_pos (by norm_num) (S.positive 0)
  rw [or_iff_right (mul_ne_zero hp.ne' hh),or_iff_right hh]
  refine exists_congr fun x => ?_
  rw [R.add,R.scale,S.exchange,D.gradient S R]
  have ht : -2/C < 0 := div_neg_of_neg_of_pos (by norm_num) S.casimir
  have H : 2 * χ 0 * h * (h * (-2/C * χ x) + -2/C * u c x) =
      ((2 * χ 0) * (-2/C) * χ x) * (h * (h + u c x / χ x)) := by
    have := (S.positive x).ne'
    field_simp
    ring
  rw [H,← smul_eq_mul,smul_pos_iff_of_neg_left (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp ht)
    (S.positive x))]

end Kpz.ThermalHierarchy
