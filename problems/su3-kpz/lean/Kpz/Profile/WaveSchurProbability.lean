module

public import Kpz.Profile.WaveSchurScaledLaw
public import Kpz.Profile.WaveSchurWeak

/-!
# Exponential tails of the scaled integer law

The left tail estimate is valid at every tilt. On the right a bound
on the scaled tilt fixes the exponential weight in the recurrence.
Both bounds survive interpolation between consecutive sites.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

namespace Mesh

variable (M : Mesh)

/-- The law of h(J−2L) when the aspect ratio is exp(2hy). -/
def sample (y : ℝ) : ProbabilityMeasure ℝ := ⟨M.scaledLaw (y*M.h/2),inferInstance⟩

lemma sample_cdf (y : ℝ) {x : ℝ} (hx : M.s 0 ≤ x) :
    ProbabilityTheory.cdf (M.sample y) x = M.cdf (|y| * M.h/2) (M.site x) := by
  obtain ⟨ha,hb⟩ := M.brackets hx
  have hh := M.within (y*M.h/2) ha hb
  rw [← M.cdf_abs,abs_div,abs_mul,abs_of_pos M.pos,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  exact hh

lemma sample_left (y x : ℝ) :
    ProbabilityTheory.cdf (M.sample y) x ≤ exp 9 * exp x := by
  rcases lt_or_ge x (M.s 0) with hx|hx
  · change ProbabilityTheory.cdf (M.scaledLaw _) x ≤ _
    rw [M.below _ hx]
    positivity
  rw [M.sample_cdf y hx]
  exact (M.left_tail _ _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (M.brackets hx).1) (exp_pos _).le)

def tailBound (K : ℝ) := exp 9 + 4*tailCost K

lemma sample_bound {y K : ℝ} (hy : |y| ≤ K) (hf : (K+1)*M.h ≤ 1/2) :
    Tail.Bound (M.sample y) (tailBound K) := by
  have hk := cost_positive K
  have hr : exp 9 ≤ tailBound K := le_add_of_nonneg_right (by positivity)
  intro x
  rw [tail]
  split
  · rename_i hx
    rw [abs_neg,abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ _),abs_of_neg hx,neg_neg]
    exact (M.sample_left y x).trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
  rename_i hx
  have hp := le_of_not_gt hx
  rw [abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)),abs_of_nonneg hp]
  have h₀ : M.s 0 ≤ x := (show M.s 0 ≤ 0 by
    rw [s_zero]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans hp
  have hb := (M.brackets h₀).2
  rw [step] at hb
  by_cases hn : 0 ≤ M.s (M.site x)
  · rw [M.sample_cdf y h₀]
    have ht : M.TiltBound (|y| * M.h/2) K := by
      have hh := M.pos
      refine ⟨by positivity,?_,hf⟩
      rwa [tilt,show 2*(|y| * M.h/2)/M.h = |y| by field_simp]
    have he : exp (-M.s (M.site x)) ≤ 2*exp (-x) := by
      refine (exp_le_exp.mpr (show -M.s (M.site x) ≤ M.h + -x by linarith only [hb])).trans ?_
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [M.exp_h,M.small]) (exp_pos _).le
    refine (M.right_tail ht hn).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
    rw [show 2*tailCost K*(2*exp (-x))=4*tailCost K*exp (-x) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos _).le) (exp_pos _).le
  have hh : 1 ≤ exp 9 * exp (-x) := by
    rw [← exp_add,one_le_exp_iff]
    linarith only [hb,M.small,hn]
  exact (sub_le_self _ (ProbabilityTheory.cdf_nonneg _ _)).trans
    (hh.trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le))

end Mesh

namespace Zoom

variable {ι : Type*} (A : Zoom ι) {y : ℝ} {b : ι → ℝ}

def moving (hb : Tendsto b A.U (𝓝 y)) : Ray A |y| where
  t i := |b i| * (A.grid i).h/2
  nonneg i := div_nonneg (mul_nonneg (abs_nonneg _) (A.grid i).pos.le) (by norm_num)
  limit := by
    refine hb.abs.congr' (.of_forall fun i => ?_)
    have hh := (A.grid i).pos
    unfold Mesh.tilt
    field_simp

theorem sample_limit (T : Tilt) (hb : Tendsto b A.U (𝓝 y)) (x : ℝ) :
    Tendsto (fun i => cdf ((A.grid i).sample (b i)) x) A.U (𝓝 (T.P |y| x)) := by
  let R := A.moving hb
  have ht := R.cdf_limit _ _ (A.atSite_track x)
  obtain ⟨_,_,hu,hv,_⟩ := R.identify T (abs_nonneg y)
  rw [hu,hv] at ht
  refine ht.congr' ?_
  filter_upwards [A.room x] with i hi
  exact ((A.grid i).sample_cdf _ hi.le).symm

end Zoom

end Kpz.Profile.Schur
