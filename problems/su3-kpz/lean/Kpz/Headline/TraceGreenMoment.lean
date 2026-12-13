import Kpz.Headline.TraceGreenEnvelope

/-!
# Integrated Green bounds in a wide strip

The inverse quadratic envelope has explicit integral. In particular
summing over the height index costs no factor of the dimension.
-/

noncomputable section

open Real Set Filter MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d : ℕ} {s A E δ : ℝ} {f : Fin 2 → ℝ → ℝ} {g v : ℝ → ℝ}

def majorant (d : ℕ) (s u : ℝ) := 2*s^2/d/lower s u

lemma integral_majorant (d : ℕ) (hs : 0 < s) :
    Integrable (majorant d s) ∧ (∫ u, majorant d s u) ≤ 13*s/d := by
  let U := 0.49*s
  have h : 0 < U := by unfold U; positivity
  have h₁ : majorant d s = fun u => 2*s^2/d*(U^2)⁻¹*(1+(U⁻¹*u)^2)⁻¹ := by
    funext u
    rw [majorant,lower,mul_assoc,← mul_inv]
    change 2*s^2/d/(U^2+u^2) = _
    rw [div_eq_mul_inv (2*s^2/d)]
    congr 2
    field_simp
  rw [h₁]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero h.ne')).const_mul _,?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr h)]
  calc
    _ = (2*π/0.49)*(s/d) := by unfold U; field_simp
    _ ≤ 13*(s/d) := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_lt_d2]) (by positivity)
    _ = _ := by ring

lemma Envelope.control (hf : Envelope s d 2 f) (hs : 0 < s)
    (ha : 0 ≤ A) (hg : ∀ u, |g u| ≤ A*f 0 u) (he : 0 ≤ E)
    (hv : ∀ u, |v u| ≤ E*(s+|u|)^2) :
    |∫ u, g u * v u| ≤ A*E*(13*s/d) := by
  obtain ⟨hi,hb⟩ := integral_majorant d hs
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi.const_mul (A*E)) (.of_forall fun u => ?_)).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (hg u) (hv u) (abs_nonneg _) (mul_nonneg ha (hf.pos u))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hf.weight u) (by positivity)

lemma Envelope.zero (hf : Envelope s d 2 f) (hs : 0 < s) (he : 0 ≤ E)
    (hv : ∀ u, |v u| ≤ E*(s+|u|)^2) :
    |∫ u, f 0 u * v u| ≤ E*(13*s/d) := by
  simpa only [one_mul] using hf.control (g := f 0) hs (show (0:ℝ) ≤ 1 by norm_num)
    (fun u => by rw [abs_of_nonneg (hf.pos u),one_mul]) he hv

lemma Envelope.one (hf : Envelope s d 2 f) (hs : 0 < s) (he : 0 ≤ E)
    (hv : ∀ u, |v u| ≤ E*(s+|u|)^2) :
    |∫ u, f 1 u * v u| ≤ E*(54/d) := by
  apply (hf.control hs (show 0 ≤ 4.1/s by positivity) _ he hv).trans
  · calc
      _ = E*((4.1*13)/d) := by field_simp
      _ ≤ _ := by gcongr; norm_num
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  exact hf.first u

lemma Envelope.shift (hf : Envelope s d 2 f) (hs : 0 < s) (he : 0 ≤ E)
    (hv : ∀ u, |v u| ≤ E*(s+|u|)^2) (hδ : 0 ≤ δ) (hu : δ ≤ s) :
    |∫ u, f 0 u * v (u+δ)| ≤ E*(52*s/d) := by
  have ht (u : ℝ) : |v (u+δ)| ≤ 4*E*(s+|u|)^2 := by
    have hl : s+|u+δ| ≤ 2*(s+|u|) := by
      have h₀ := abs_add_le u δ
      rw [abs_of_nonneg hδ] at h₀
      linarith [abs_nonneg u]
    refine (hv _).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) he).trans_eq
      (by ring)
  exact (hf.zero hs (by positivity) ht).trans_eq (by ring)

lemma Envelope.approx (hf : Envelope s d 2 f) (hs : 0 < s) (he : 0 ≤ E)
    (hv : ∀ u, |v u| ≤ E*(s+|u|)^2) (hδ : 0 ≤ δ) (hu : δ ≤ s/20) :
    |∫ u, (f 0 (u-δ)-f 0 u-δ*f 1 u)*v u| ≤ 364*E*δ^2/d/s :=
  (hf.control hs (by positivity) (hf.second δ hδ hu) he hv).trans_eq (by field_simp; ring)

end Kpz.Headline.Static.Comparison.Green
