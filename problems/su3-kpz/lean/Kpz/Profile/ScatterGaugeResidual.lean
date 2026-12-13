import Kpz.Profile.ScatterGaugeShearSupport

/-!
# Uniform fourth-power bound for the residual intensity

The signed difference between a transported time law and its
unmodified counterpart has the size and rapidity decay of a spatial
law. Truncation is performed on the incoming labels, so even the
support of the transported law must be checked.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h B : ℝ} {p : Place}

lemma outgoing (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (hp : p ∈ upper) (h : transported C d ε s p ≠ 0) :
    p ∈ zone ∧ |ε*p.2| ≤ 1/8 := by
  let z := move (-s*ε) p
  have hz : source C d ε z ≠ 0 := (div_ne_zero_iff.mp h).1
  have hr : z ∈ retained ε := by
    by_contra hn
    exact hz (Set.indicator_of_notMem hn _)
  unfold source at hz
  rw [Set.indicator_of_mem hr] at hz
  have h₁ := moved_bound he hs (support hz) (by linarith : ε ≤ 1/32) le_rfl hr
  have hi : move (s*ε) z = p := by
    simpa only [z,neg_mul,neg_neg] using undo (-s*ε) hp
  rw [hi] at h₁
  exact ⟨h₁.1,h₁.2.trans (by norm_num)⟩

lemma retained_inside (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (hp : p ∈ core) (hv : |ε*p.2| ≤ 1/128) :
    move (-s*ε) p ∈ retained ε :=
  (moved_bound he (show |-s| ≤ 1 by simpa using hs) hp hε (by norm_num) hv).2.trans
    (by norm_num)

lemma unit_envelope (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : Place, |shape C d p.1 p.2| ≤ B/(1+|p.2|)^5 := by
  have hd := (NeZero.one_le : 1 ≤ d)
  obtain ⟨B,hb⟩ := cell_bounds C hd (le_refl 1) 1
  exact ⟨B,hb.positive,fun p => hb.continuum_bound hd (le_refl 1) zero_lt_one p.1 p.2⟩

lemma clipped (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1)
    (hp : p ∈ upper) (h : residual C d ε s p ≠ 0) : p ∈ zone := by
  by_cases ht : transported C d ε s p = 0
  · have h₁ : shape C d p.1 p.2 ≠ 0 := fun hz => h (by simp [residual,ht,hz])
    exact core_zone (support h₁)
  exact (outgoing he hε hs hp ht).1

theorem residual_bound (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/128 → ∀ s : ℝ, |s| ≤ 1 →
      ∀ p ∈ upper, |residual C d ε s p| ≤ B/(1+|p.2|)^4 := by
  obtain ⟨U,hU,hu⟩ := pull_bound C d
  obtain ⟨V,hV,hv⟩ := unit_envelope C d
  let B := max U (128*V)
  have hB : 1 ≤ B := hU.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro ε he hε s hs p hp
  by_cases h : residual C d ε s p = 0
  · rw [h,abs_zero]
    positivity
  have hz := clipped he hε hs hp h
  have ht : 0 < 1+|p.2| := by positivity
  by_cases hcond : |ε*p.2| ≤ 1/8 ∧ move (-s*ε) p ∈ retained ε
  · have hs' : |-s*ε| * (1+|p.2|) ≤ 1/4 := by
      have hh := hcond.1
      rw [abs_mul,abs_of_pos he] at hh
      rw [abs_mul,abs_neg,abs_of_pos he]
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left he.le hs) ht.le).trans ?_
      linarith
    have hr : transported C d ε s p = pull C d (-s*ε) p := by
      rw [transported,source,Set.indicator_of_mem hcond.2,pull]
    rw [residual,hr,abs_div,abs_of_pos he,div_le_iff₀ he]
    refine (hu p hz (-s*ε) hs').trans ?_
    rw [abs_mul,abs_neg,abs_of_pos he,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (mul_le_of_le_one_left he.le hs) (by positivity) (by linarith)) (by positivity)
  have ht' : transported C d ε s p = 0 := by
    by_contra hn
    exact hcond ⟨(outgoing he hε hs hp hn).2,by
      by_contra hf
      exact hn (by rw [transported,source,Set.indicator_of_notMem hf,zero_div])⟩
  have h₁ : shape C d p.1 p.2 ≠ 0 := fun hz => h (by simp [residual,ht',hz])
  have h₂ : 1/128 ≤ |ε*p.2| := le_of_not_ge fun hn =>
    hcond ⟨hn.trans (by norm_num),retained_inside he hε hs (support h₁) hn⟩
  rw [abs_mul,abs_of_pos he] at h₂
  rw [residual,ht',zero_sub,abs_div,abs_neg,abs_of_pos he]
  refine (div_le_div_of_nonneg_right (hv p) he.le).trans ?_
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  have hh : V ≤ B*((1+|p.2|)*ε) := by
    calc V = 128*V*(1/128) := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (by linarith) (by norm_num) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le 4)]

end Shear
end Kpz.Profile.Gauge
