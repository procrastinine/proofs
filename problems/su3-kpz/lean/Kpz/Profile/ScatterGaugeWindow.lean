import Kpz.Profile.WaveIncrement
import Kpz.Profile.WaveMoments

/-!
# Removing a symmetric spectral window

A symmetric packet has a smaller error than a single displaced wave.
The two-thirds estimate for the difference of squared frequencies
gives a four-thirds power of the displacement in this comparison.
-/

noncomputable section
open Real Matrix MeasureTheory Set
namespace Kpz.Profile

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {P B L : ℝ}

theorem StrongLimit.response_second (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hb : 2 ≤ B) (hB : ∀ p, G p ≤ B) (hp : 1 ≤ P) (y : ℝ) :
    |(response G (P+y) + response G (P-y))/2 - response G P| ≤
      32*B*P^(2/3:ℝ)*|y|^(4/3:ℝ) := by
  have hb' : 0 ≤ B := by linarith
  have hp' := zero_lt_one.trans_le hp
  have hy : response G (P+y) + response G (P-y) =
      response G (P+|y|) + response G (P-|y|) := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,←sub_eq_add_neg,sub_neg_eq_add,add_comm]
  rw [hy]
  by_cases hl : |y| ≤ P
  · rcases eq_or_lt_of_le (abs_nonneg y) with h|h
    · rw [←h,show response G (P+0) + response G (P-0) = 2 * response G P by simp;ring,
        mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_self,abs_zero]
      positivity
    have H := (hg.weighted_increment_pair hd hq h₀ ht hb' hB h hl).2
    let D := (1+|y|/P)^2 * G (P+|y|) + (1-|y|/P)^2 * G (P-|y|) - 2*G P
    rw [show (response G (P+|y|) + response G (P-|y|))/2 - response G P =
      -(P^2 / 2 * D) by unfold response D;field_simp;ring,abs_neg,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ P^2/2)]
    apply (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ P^2/2)).trans_eq
    have he : P^2 = P^(2/3:ℝ)*P^(4/3:ℝ) := by
      rw [← Real.rpow_add hp']; norm_num
    rw [he,Real.div_rpow h.le hp'.le]
    field_simp
    norm_num
  · have hu := hg.response_bounds hd hq h₀ ht
    have h₁ := abs_le.mp (hu (P+|y|))
    have h₂ := abs_le.mp (hu (P-|y|))
    have h₃ := abs_le.mp (hu P)
    refine le_trans (b := 2) (abs_le.mpr (by constructor <;> linarith)) ?_
    exact (show 2 ≤ 32*B by linarith).trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 2/3))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hp.trans (le_of_not_ge hl))
        (by norm_num))))

namespace Gauge

/-- The real part of a spatial packet transported a distance `4s`. -/
def component (F : ℝ → ℝ) (P L s z : ℝ) :=
  (F (P+z/L)*cos (4*(P+z/L)*s)+F (P-z/L)*cos (4*(P-z/L)*s))/2

def packet (ν : ProbabilityMeasure ℝ) (F : ℝ → ℝ) (P L s : ℝ) :=
  ∫ z, component F P L s z ∂(ν : Measure ℝ)

def spacing (P : ℝ) := π/(4*P)

lemma spacing_pos (hp : 1 ≤ P) : 0 < spacing P := by
  unfold spacing
  have := zero_lt_one.trans_le hp
  positivity

lemma spacing_le (hp : 1 ≤ P) : spacing P ≤ P⁻¹ := by
  have hp' := zero_lt_one.trans_le hp
  rw [spacing,←one_div,div_le_div_iff₀ (by positivity) hp']
  nlinarith [Real.pi_lt_four]

lemma component_node (F : ℝ → ℝ) (hp : 1 ≤ P) (L z : ℝ) (i : ℕ) :
    component F P L (i*spacing P) z =
      (-1)^i * (cos (4*(z/L)*(i*spacing P)) * ((F (P+z/L)+F (P-z/L))/2)) := by
  have hp' := zero_lt_one.trans_le hp
  have h : 4*P*(i*spacing P) = i*π := by unfold spacing;field_simp
  rw [component,mul_add (4:ℝ),mul_sub (4:ℝ),add_mul,sub_mul,h,Real.cos_add,
    Real.cos_sub,Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
  ring

end Gauge
end Kpz.Profile
