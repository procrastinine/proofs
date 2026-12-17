import Kpz.ModeExclusion.CumulantReduction
import Kpz.ModeExclusion.SmearedDecay

/-!
# A bound for the two-point contribution to the fourth cumulant

The estimate is uniform in the number of observation blocks.
An upper bound on the lag-zero term permits omitting equal times
from the field test altogether.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

def squaredSignal (G : ℝ → ℝ) (t M : ℕ) :=
  (M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, (smeared G t i j)^2

def lagCost (q : Matrix (Fin d) (Fin d) ℂ) (G : ℝ → ℝ) (t M : ℕ) :=
  if t = 0 then 6 * bound q else 12 * squaredSignal G t M

lemma square_le_one (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t M : ℕ) :
    squaredSignal G t M ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl|hM
  · simp [squaredSignal]
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [squaredSignal,inv_mul_le_iff₀ hm,mul_one]
  let R (p : ℝ) := response G (p*(t:ℝ)^(2/3:ℝ))
  have hr : Measurable R := (hg.response_continuous.comp
    (continuous_id.mul continuous_const)).measurable
  have hb : ∀ p, |R p| ≤ 1 := fun p => hg.response_bounds hd hh h0 ht _
  have he : cosineIncrement (fun p => R p^2) 1 ≤ 1 := by
    calc
      _ ≤ (∫ p, ‖1-phase (1*p)‖^2 ∂momentumMeasure) := by
        apply integral_mono (response_sq_int hr hb) (chord_mass 1).1
        intro p
        exact mul_le_of_le_one_right (sq_nonneg _) (by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hb p))
      _ = 1 := by rw [(chord_mass 1).2,abs_one]
  calc
    _ ≤ ∑ _i ∈ range M, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have hs := cosine_bessel hr hb (range M) i
      simp only [unit_kernel] at hs
      exact hs.trans he
    _ = _ := by simp

lemma cost_small (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hdec : Tendsto (response G) atTop (𝓝 0)) :
    UpperZero (lagAverage (lagCost q G)) := by
  apply UpperZero.average (M := max (6*bound q) 12)
  · intro ε hε
    filter_upwards [smeared_decay hg hd hh h0 ht hdec (ε/12) (by positivity),
      eventually_gt_atTop (0:ℕ)] with t he ht'
    refine .of_forall fun M => ?_
    rw [lagCost,ite_eq_right ht'.ne',squaredSignal]
    linarith only [he M]
  · intro t M
    rw [lagCost]
    split
    · exact le_max_left _ _
    · exact le_trans (by linarith only [square_le_one hg hd hh h0 ht t M]) (le_max_right _ _)

lemma observed_zero (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (N M : ℕ) :
    observed q N 0 M ≤ bound q := by
  rw [observed,forward,Nat.cast_zero,mul_zero,Bond.U_zero,← RCLike.re_to_complex,
    ← @norm_sq_eq_re_inner ℂ]
  exact norm_probe hh ht hn N M

end Kpz.ModeExclusion.Microscopic
