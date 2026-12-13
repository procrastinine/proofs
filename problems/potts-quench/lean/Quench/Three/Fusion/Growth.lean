module

public import Quench.Three.Fusion.Outside
public import Quench.Three.Contour.HarmonicCore

/-!
# The two rectangles for the crossed transfer

One rectangle reaches real part 5/2, using the reciprocal tangent on
the remote edge. The other uses the stronger modulus estimate at real
part two up to a height permitted by Julia's inequality. The estimates
are uniform in the level and in the size of the ring.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion HarmonicBox

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t : ℂ} {A Y : ℝ}

theorem C_slice (hn : 0 < n) (hA : 0 ≤ A)
    (H : ∀ z, verticalZone z → ‖L.C β z‖ ≤ exp (n * (A * (1+|z.im|))))
    (hY : 1 ≤ Y) (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 5/2) (hy : |t.im| = Y) :
    ‖L.C β t‖ ≤ exp (log 6 + n * (sliceScale A * exp (-(4/3)*Y))) := by
  have hd (z : ℂ) (hz : z ∈ box (1/2) (5/2) 1 (4*Y)) :
      DifferentiableAt ℂ (L.C β) z ∧ DifferentiableAt ℂ (L.C β) (-z) := by
    obtain ⟨ha,hb,hc,-⟩ := hz
    have hx : |z.re| ≤ 5/2 := by rw [abs_le]; constructor <;> linarith
    exact ⟨L.C_diff β hx (.inr (by linarith)), L.C_diff β (by simpa using hx)
      (.inr (by simp; linarith))⟩
  obtain ⟨f,u,hu,hv,hw,hf,hg⟩ : ∃ (f : ℂ → ℂ) (u : ℂ), u.re = t.re ∧ u.im = Y ∧
      ‖L.C β t‖ = ‖f u‖ ∧
      (∀ z ∈ box (1/2) (5/2) 1 (4*Y), DifferentiableAt ℂ f z) ∧
      ∀ z ∈ box (1/2) (5/2) 1 (4*Y), ∃ w : ℂ,
        w.re = z.re ∧ |w.im| = z.im ∧ ‖f z‖ = ‖L.C β w‖ := by
    rcases le_total 0 t.im with h | h
    · refine ⟨L.C β,t,rfl,(abs_of_nonneg h).symm.trans hy,rfl,fun z hz => (hd z hz).1,?_⟩
      exact fun z hz => ⟨z,rfl,abs_of_nonneg (by linarith [hz.2.2.1]),rfl⟩
    refine ⟨fun z => L.C β (-z),star t,by simp,?_,?_,?_,?_⟩
    · simpa using (abs_of_nonpos h).symm.trans hy
    · simp only [C_mirror, norm_star]
    · exact fun z hz => ((hd z hz).2.comp z (f := fun z => -z) (by fun_prop))
    intro z hz
    refine ⟨star z,by simp,by simp [abs_of_nonneg (show 0 ≤ z.im by linarith [hz.2.2.1])],?_⟩
    rw [← norm_star (L.C _ (star z)), ← L.C_mirror, star_star]
  rw [hw]
  refine upper_slice (Nat.cast_nonneg n) hA hY hf ?_ ?_ ?_
    (by rw [hu]; exact ht) (by rw [hu]; exact ht') hv
  · intro z hz
    obtain ⟨w,hr,hi,hw⟩ := hg z hz
    rw [hw, ← hi]
    exact H w (.inr ⟨hr.symm ▸ hz.1,hr.symm ▸ hz.2.1,hi.symm ▸ hz.2.2.1⟩)
  · intro z hz h
    obtain ⟨w,hr,-,hw⟩ := hg z hz
    rw [hw]
    exact (L.C_edge β hn (hr.trans h)).trans root_three_le
  · intro z hz h
    obtain ⟨w,hr,hi,hw⟩ := hg z hz
    rw [hw, ← hi]
    exact L.C_far_bound β hn (hr.trans h) (hi.symm ▸ hz.2.2.1)

theorem C_rectangle_right (hn : 0 < n) (hA : 0 ≤ A)
    (H : ∀ z, verticalZone z → ‖L.C β z‖ ≤ exp (n * (A * (1+|z.im|))))
    (hY : 1 ≤ Y) (hδ : (4*L.deficit β/π)*exp (π*Y) ≤ 1/2)
    (ht : 1/2 ≤ t.re) (ht' : t.re ≤ 2) (hy : |t.im| ≤ Y) :
    ‖L.C β t‖ ≤ exp (log 6 + n * exp (-(10/3)*Y) * (coreScale A * exp (2*|t.im|))) := by
  refine central_rectangle (Nat.cast_nonneg n) hA ?_ ?_ ?_ ht ht' hy
  · rintro z ⟨ha,hb,-,-⟩
    have hx : |z.re| < 5/2 := by rw [abs_lt]; constructor <;> linarith
    exact L.C_diff β hx.le (.inl hx)
  · rintro z ⟨-, -, hc, hd⟩ (h|h)
    · exact (L.C_edge β hn h).trans root_three_le
    refine L.C_outer_bound β hn h (le_trans ?_ hδ)
    have h₀ := L.deficit_nonneg β hn ell_three ell_pos.le ell_upper
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hc,hd⟩) pi_pos.le)) (by positivity)
  exact fun z hz h => L.C_slice β hn hA H hY hz.1 (by linarith [hz.2.1]) h

theorem C_rectangle (hn : 0 < n) (hA : 0 ≤ A)
    (H : ∀ z, verticalZone z → ‖L.C β z‖ ≤ exp (n * (A * (1+|z.im|))))
    (hY : 1 ≤ Y) (hδ : (4*L.deficit β/π)*exp (π*Y) ≤ 1/2)
    (ht : |t.re| ≤ 2) (hy : |t.im| ≤ Y) :
    ‖L.C β t‖ ≤ exp (log 6 + n * exp (-(10/3)*Y) * (coreScale A * exp (2*|t.im|))) := by
  rcases le_total |t.re| (1/2) with h | h
  · have hs := coreScale_nonneg hA
    exact ((L.C_bound β hn h).trans root_three_le).trans
      ((exp_log (by norm_num : (0:ℝ)<6)).symm.le.trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))))
  rcases le_total 0 t.re with hx | hx
  · rw [abs_of_nonneg hx] at h ht
    exact L.C_rectangle_right β hn hA H hY hδ h ht hy
  rw [abs_of_nonpos hx] at h ht
  have hh := L.C_rectangle_right β hn hA H hY hδ (t := -star t)
    (by simpa using h) (by simpa using ht) (by simpa using hy)
  rw [L.C_mirror, norm_star] at hh
  simpa using hh

end Level

end Quench.Potts.Three.Spectral
end
