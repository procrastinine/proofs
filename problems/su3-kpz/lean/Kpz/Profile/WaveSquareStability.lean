module

public import Kpz.Profile.WaveSquareEquation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stability in the moving Schur basis

The estimate for the derivative comes from the two operator equations.
Bounding the squared norm avoids differentiating the
norm where the two kernels coincide.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L n T t F : ℝ} {X : ℝ → E}

private lemma barrier_bound (hL : 1 ≤ L) (hF : 0 < F) (h : 144*L^2*F < 1)
    (hT : T ≤ L) (ht : t ∈ Icc 0 T) :
    0 < (L/2+5.5*t)*F ∧ (L/2+5.5*t)*F ≤ 6*L*F ∧ 6*L*F ≤ 1 := by
  have hl := zero_lt_one.trans_le hL
  have ht₀ := ht.1
  have hs : 6*L ≤ 144*L^2 := by nlinarith only [hL]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by linarith only [ht.2,hT]) hF.le,
    (mul_le_mul_of_nonneg_right hs hF.le).trans h.le⟩

omit [CompleteSpace E] in
private theorem stability (h₀ : X 0 = 0) (hc₀ : ContinuousOn X (Icc 0 T))
    (hg : ∀ s ∈ Ico 0 T, ∃ V, HasDerivWithinAt X V (Ici s) s ∧
      (‖X s‖ ≤ 1 → ⟪X s,V⟫ ≤ ‖X s‖ * (‖X s‖^2 + 4*F)))
    (hL : 1 ≤ L) (hF : 0 < F)
    (hf : 144*L^2*F < 1) (hT : T ≤ L) (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ 6*L*F := by
  choose! V hv hf' using hg
  let C (s : ℝ) := (L/2+5.5*s)*F
  have hc (s : ℝ) : HasDerivAt (fun r => C r ^ 2) (2*C s*(5.5*F)) s := by
    have hg : HasDerivAt C (5.5*F) s := by
      simpa using (((hasDerivAt_id' s).const_mul 5.5).const_add (L/2)).mul_const F
    simpa using! hg.pow 2
  have he (s : ℝ) (hs : s ∈ Ico 0 T) (heq : ‖X s‖^2 = C s^2) :
      2 * ⟪X s,V s⟫ < 2*C s*(5.5*F) := by
    obtain ⟨hp,hl,hu⟩ := barrier_bound hL hF hf hT (Ico_subset_Icc_self hs)
    have he : ‖X s‖ = C s := (sq_eq_sq₀ (norm_nonneg _) hp.le).mp heq
    have hw := hf' s hs (he.trans_le (hl.trans hu))
    rw [he] at hw
    have hz : C s^2+4*F < 5.5*F := by
      have ha : C s^2 ≤ (6*L*F)^2 := pow_le_pow_left₀ hp.le hl 2
      linarith only [ha,mul_lt_mul_of_pos_right hf hF,hF]
    linarith only [hw,mul_lt_mul_of_pos_left hz (show 0 < C s from hp)]
  obtain ⟨hp,hl,_⟩ := barrier_bound hL hF hf hT ht
  refine le_trans (b := C t) ?_ hl
  apply (sq_le_sq₀ (norm_nonneg _) hp.le).mp
  exact image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => ‖X s‖^2) (hc₀.norm.pow 2)
    (fun s hs => (hv s hs).norm_sq) (by simp [h₀,sq_nonneg]) hc he ht

lemma forcing_pos (hL : 1 < L) (hn : L^9 ≤ n) : 0 < forcing L n := by
  have hl := zero_lt_one.trans hL
  have ht := Real.log_pos hL
  have hn₀ := (pow_pos hl _).trans_le hn
  unfold forcing
  positivity

lemma forcing_bound (hL : 1 < L) (hn : L^9 ≤ n) :
    forcing L n ≤ 10^72*(log L)^4/L^6 := by
  have hl := zero_lt_one.trans hL
  have ht := Real.log_pos hL
  have hn₀ := (pow_pos hl _).trans_le hn
  calc
    forcing L n ≤ (10^36 * L^6 * (log L)^2 / L^9)^2 := by
      unfold forcing
      gcongr
    _ = _ := by field_simp

lemma forcing_small (hL : 10^27 ≤ L) (hn : L^9 ≤ n) :
    144*L^2*forcing L n < 1 := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl₀ := zero_lt_one.trans hl
  have ht := Real.log_pos hl
  have hc : 10^75 * (log L)^4 / L^4 < 1 := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_one,
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    have ha := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at ha
    have hb := Real.log_le_sub_one_of_pos (show 0 < log L / 10^2 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hb
    norm_num at ha hb ⊢
    linarith only [ha,hb,log_ten_lower]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (forcing_bound hl hn) (by positivity)) _
  refine lt_of_le_of_lt ?_ hc
  field_simp
  norm_num

theorem Moving.bound {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {e : Basis G H} {I : HilbertIdeal E (Schur.Op H)}
    (h : Moving e I X L n T) (hL : 10^27 ≤ L)
    (hn : L^9 ≤ n) (ht : 0 ≤ T) (hT : T ≤ L) : ‖X T‖ ≤ 6*L*forcing L n := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  exact stability h.initial h.continuous (h.growth hL hn hT) hl.le (forcing_pos hl hn)
    (forcing_small hL hn) hT ⟨ht,le_rfl⟩

end Kpz.Profile.UniformColour.Certificate.Square
