import Kpz.Profile.ScatterMomentTriad
import Kpz.Profile.WaveFrequencyTest

/-!
# A first absolute moment bound from three simultaneous tests

The two single-row derivatives can be aligned in the complex plane.
Adding the derivative of the mixed row, with the norm estimate on the
skew part of the sum, gives the three-phase inequality at fixed momentum.
-/

noncomputable section
open Filter Topology Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows
  Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {k h S C : ℝ} {A B : Kf d →L[ℂ] Kf d}

lemma derivativePair_abs (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) (hT : ‖A‖ ≤ 1) :
    (derivativePair q k A).re ≤ freqMoment (Sk q k) 1 := by
  let μ : ProbabilityMeasure ℝ := ⟨Sk q k,(swapBond d).Sk_prob hh h₀ ht k⟩
  have hi : Integrable abs (μ : Measure ℝ) :=
    integrable_abs_of_ward (Ik_univ hh h₀ ht k) (Sk_ward hh h₀ ht k)
  let x := (⟪ek q k,A (ek q k)⟫_ℂ).re
  let D := (derivativePair q k A).re - freqMoment (Sk q k) 1
  by_contra! h
  have hD : 0 < D := sub_pos.mpr h
  let b := (2+|x|)/D
  have hb : 0 < b := by unfold b;positivity
  have he := (derivativePair_dual hh h₀ ht hA hT b).trans (Frequency.sqrt_integral_le hi b)
  rw [abs_of_pos hb] at he
  change x + b * (derivativePair q k A).re ≤ b * freqMoment (Sk q k) 1 + 1 at he
  have hm : b * D = 2+|x| := div_mul_cancel₀ _ hD.ne'
  unfold D at hm
  linarith [neg_le_abs x]

lemma derivativePair_smul (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) (A : Kf d →L[ℂ] Kf d) (z : ℂ) :
    derivativePair q k (z • A) = z * derivativePair q k A := by
  rw [derivativePair,derivativePair,smul_apply,inner_smul_right (ck k • xk q k)]

lemma derivativePair_sub (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) (A B : Kf d →L[ℂ] Kf d) :
    derivativePair q k (A-B) = derivativePair q k A - derivativePair q k B := by
  rw [derivativePair,derivativePair,derivativePair,sub_apply,inner_sub_right (ck k • xk q k)]

lemma derivativePair_add (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) (A B : Kf d →L[ℂ] Kf d) :
    derivativePair q k (A+B) = derivativePair q k A + derivativePair q k B := by
  rw [derivativePair,derivativePair,derivativePair,add_apply,inner_add_right (ck k • xk q k)]

theorem derivativePair_skewTest (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) (hC : 0 < C) (hn : ‖skewTest C A‖ ≤ 1) :
    (derivativePair q k A).re ≤ C * freqMoment (Sk q k) 1 := by
  have he := derivativePair_abs hh h₀ ht ((hA.sub hA.adj).smul _) hn
  rw [derivativePair_smul,derivativePair_sub,derivativePair_skew hh h₀ ht hA,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.sub_re,Complex.neg_re,Complex.conj_re,
    inv_mul_le_iff₀ (by positivity)] at he
  linarith

lemma align_phase (w : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (z*w).re = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨0,by simp,by simp [h]⟩
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h
  refine ⟨conj w/(‖w‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  · rw [div_mul_eq_mul_div,mul_comm _ w,Complex.mul_conj',sq,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hp.ne'),Complex.ofReal_re]

theorem triad_first (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) (hB : timeInvariant k B) (hnA : ‖A‖ ≤ 1) (hnB : ‖B‖ ≤ 1)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (hs : 0 < S) (he : S^2 = 1-h^2) :
    (1-2*h^2)*‖derivativePair q k B - derivativePair q k A‖ +
      h*(derivativePair q k (ContinuousLinearMap.adjoint A * B)).re ≤
        (2*S^3)*freqMoment (Sk q k) 1 := by
  obtain ⟨z,hz,hz'⟩ := align_phase (derivativePair q k B - derivativePair q k A)
  have hT := triad_contraction hnA hnB hz hh hp hs he
  have hi : timeInvariant k (triad A B z h) :=
    (((hB.sub hA).smul z).smul _).add ((hA.adj.mul hB).smul _)
  have hi' := derivativePair_skewTest hq h₀ ht hi (by positivity : 0 < 2*S^3) hT
  rw [triad,derivativePair_add,derivativePair_smul,derivativePair_smul,derivativePair_smul,
    derivativePair_sub,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hz'] at hi'
  exact hi'

end Kpz.Profile.Optical
