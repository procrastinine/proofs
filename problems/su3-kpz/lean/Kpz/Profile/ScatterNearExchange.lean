import Kpz.Profile.ScatterShiftMoment
import Kpz.Profile.ScatterPoincare
import Kpz.Profile.ScatterAuxiliary

/-!
# Fluctuation of a small real exchange

For each fixed pair the operator norm is at most two in some
neighborhood of zero. The size of that neighborhood will not be
used. Within it the Casimir gap and the shifted inverse estimate
give a bound linear in the displacement, with a coefficient growing
only as the square root of a logarithm.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Filter Topology Kpz.CurrentBound Kpz.Rows.Gate Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s : ℕ} [NeZero d] {w : ℝ}

def centeredExchange (M : Mat ι) := M - tauA M • 1

def fluctuationFactor (S : Kpz.LaxFamily.Setting n d) :=
  Real.sqrt (2 * ∑ b, (4 * chargeFactor d * ‖S.V.T b‖)^2)

lemma fluctuationFactor_nonneg (S : Kpz.LaxFamily.Setting n d) :
    0 ≤ fluctuationFactor S := Real.sqrt_nonneg _

lemma hs_neg (A : Mat ι) : normalizedHS (-A) = normalizedHS A := by
  rw [normalizedHS,normalizedHS,hn_neg]

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

lemma near_zero_exchange : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t : ℝ, |t| ≤ δ → ‖R.stripMatrix ha₀ ha (t:ℂ)‖ ≤ 2 := by
  have hc := (R.differentiable_strip ha₀ ha (t := 0) (by simp)).continuousAt.norm
  have ht : ∀ᶠ z : ℂ in 𝓝 0, ‖R.stripMatrix ha₀ ha z‖ < 2 :=
    hc.eventually (gt_mem_nhds (by dsimp only; rw [R.strip_zero ha₀ ha,norm_one]; norm_num))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min (r/2) (1/2), by positivity,min_le_right _ _,?_⟩
  intro t ht'
  apply le_of_lt
  apply h
  rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
  exact (ht'.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

lemma real_simultaneous (hw : |w| < 1) : R.Simultaneous (R.stripMatrix ha₀ ha (w:ℂ)) :=
  R.strip_charge ha₀ ha hw

lemma first_commutator (hw : |w| < 1) (q : Mat (Fin d)) :
    let C := R.stripMatrix ha₀ ha (w:ℂ)
    let A := auxHom ι ι (R.action q)
    A*C - C*A = -(C * R.shiftCharge ha₀ ha q w) := by
  have hh := (R.real_simultaneous ha₀ ha hw q).eq
  rw [pairCharge,Matrix.mul_add,Matrix.add_mul] at hh
  have hi := mul_eq_one_comm.mp (R.strip_inverse ha₀ ha (t := (w:ℂ)) hw)
  dsimp only [shiftCharge]
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [neg_sub,sub_eq_sub_iff_add_eq_add]
  exact hh.symm.trans (add_comm _ _)

include hs in
lemma first_commutator_hs (hw : |w| ≤ 1/2) (hn : ‖R.stripMatrix ha₀ ha (w:ℂ)‖ ≤ 2)
    {q : Mat (Fin d)} (htr : trace q = 0) :
    let C := R.stripMatrix ha₀ ha (w:ℂ)
    let A := auxHom ι ι (R.action q)
    normalizedHS (A*C - C*A) ≤ 4 * chargeFactor d * ‖q‖ * logarithm s * |w| := by
  have hw' : |w| < 1 := by linarith
  dsimp only
  rw [R.first_commutator ha₀ ha hw',hs_neg]
  refine (hs_mul_left _ _).trans
    ((mul_le_mul hn (R.shiftCharge_bound ha₀ ha hs htr hw') (normalizedHS_nonneg _)
      (by norm_num)).trans ?_)
  have h₀ := chargeFactor_nonneg d
  have h₁ := logarithm_nonneg s
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  exact le_trans (le_of_eq (by ring : 2 * (chargeFactor d * logarithm s * ‖q‖ * |w|) =
    4 * chargeFactor d * ‖q‖ * logarithm s * |w| * (1/2)))
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

include hs in
theorem exchange_fluctuation (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S)
    (hw : |w| ≤ 1/2) (hn : ‖R.stripMatrix ha₀ ha (w:ℂ)‖ ≤ 2) :
    normalizedHS (centeredExchange (R.stripMatrix ha₀ ha (w:ℂ))) ≤
      fluctuationFactor S * logarithm s * |w| := by
  let C := R.stripMatrix ha₀ ha (w:ℂ)
  have hp := normalized_poincare (R.aux S hS ha.le) hS C
  have he : ptrA C = tauA C • 1 := (R.real_simultaneous ha₀ ha (w := w) (by linarith)).site
  rw [he,map_smul,map_one] at hp
  have hf := fluctuationFactor_nonneg S
  have hl := logarithm_nonneg s
  apply (sq_le_sq₀ (normalizedHS_nonneg _) (by positivity)).mp
  refine hp.trans ?_
  rw [mul_pow,mul_pow,fluctuationFactor,Real.sq_sqrt (by positivity),
    mul_assoc 2, mul_assoc 2,Finset.sum_mul,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun b _ => ?_
  rw [R.aux_T,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (normalizedHS_nonneg _)
    (R.first_commutator_hs ha₀ ha hs hw hn (S.V.trace_T b)) _

end RectangleModule
end Kpz.Profile.Scatter
