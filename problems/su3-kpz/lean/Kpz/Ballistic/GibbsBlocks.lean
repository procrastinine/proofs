import Kpz.Ballistic.Deficit

/-!
# Gibbs probabilities in simultaneous eigenspaces

Each block contributes its dimension times its Boltzmann factor. A single
vector at the top eigenvalue suffices for the lower bound on the partition
function used below.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] {H K X : Mat α}
    {J : Type} [Fintype J] (R : Resolution (two H K) J)

include R in
lemma selfadjoint (b : Bool) : (two H K b)ᴴ = two H K b := by
  have he : two H K b = ∑ j, (R.value j b:ℂ) • R.P j := by
    conv_lhs => rw [← Matrix.mul_one (two H K b),← R.total,Finset.mul_sum]
    exact sum_congr rfl fun j _ => R.eigen j b
  rw [he,conjTranspose_sum]
  exact sum_congr rfl fun j _ => by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,(R.block j).herm]

include R in
lemma herm_first : Hᴴ = H := selfadjoint R false

lemma weight_block [Nonempty α] (j : J) :
    weight (-H) 1 * R.P j = (Real.exp (R.value j false):ℂ) • R.P j := by
  let +nondep : NormedAlgebra ℚ (Mat α) := .restrictScalars ℚ ℂ _
  have he : SemiconjBy (R.P j) (algebraMap ℝ (Mat α) (R.value j false)) H := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,
      ← Complex.coe_smul]
    exact (R.eigen j false).symm
  have h := he.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul,Matrix.mul_one,← Real.exp_eq_exp_ℝ,← Complex.coe_smul] at h
  rw [Kpz.ThermalState.weight,neg_neg,one_smul]
  exact h

lemma rank_trace (j : J) : trace (R.P j) = ((R.P j).rank:ℂ) := by
  have h : IsIdempotentElem (R.P j).toLin' := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.toLin'_mul,(R.block j).idem]
  rw [← Matrix.trace_toLin'_eq,((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace,
      Matrix.rank,Matrix.toLin'_apply']

lemma ranks : ∑ j, ((R.P j).rank:ℝ) = Fintype.card α := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_natCast,← rank_trace R]
  rw [← trace_sum,R.total,trace_one]

def prob (j : J) : ℝ := (gibbs (-H) 1 (R.P j)).re

lemma prob_total [Nonempty α] : ∑ j, prob R j = 1 := by
  unfold prob
  rw [← Complex.re_sum,← gibbs_sum,R.total,gibbs_one _ _ (by rw [conjTranspose_neg,herm_first R]),Complex.one_re]

lemma prob_pos [Nonempty α] (j : J) : 0 < prob R j := by
  have h := gibbs_positive (-H) (R.P j) 1 (by rw [conjTranspose_neg,herm_first R]) (R.block j).nonzero
  rwa [(R.block j).herm,(R.block j).idem] at h

lemma prob_eq [Nonempty α] (j : J) :
    prob R j = Real.exp (R.value j false) * (R.P j).rank / (partition (-H) 1).re := by
  have he : ((partition (-H) 1).re : ℂ) = partition (-H) 1 := by
    apply Complex.ext <;> simp [partition_im _ _ (show (-H)ᴴ = -H by rw [conjTranspose_neg,herm_first R])]
  rw [prob,gibbs,weight_block R,trace_smul,rank_trace R,← he, Complex.div_ofReal_re]
  simp [-Complex.ofReal_exp]

lemma prob_le [Nonempty α] (i j : J) :
    prob R j ≤ (R.P j).rank * Real.exp (R.value j false - R.value i false) := by
  have hz := partition_pos (-H) 1 (by rw [conjTranspose_neg,herm_first R])
  have h := prob_pos R i
  rw [prob_eq R] at h
  have hr : 1 ≤ ((R.P i).rank:ℝ) := by
    have hne : (R.P i).rank ≠ 0 := by
      intro hr
      simp [hr] at h
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
  have hu : prob R i ≤ 1 := by
    rw [← prob_total R]
    exact single_le_sum (fun j _ => (prob_pos R j).le) (mem_univ i)
  rw [prob_eq R,div_le_iff₀ hz,one_mul] at hu
  have htop := (le_mul_of_one_le_right (Real.exp_pos _).le hr).trans hu
  rw [prob_eq R,Real.exp_sub,← mul_div_assoc,mul_comm (Real.exp _)]
  exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) htop

lemma prob_eval (x : J → ℝ) (hx : ∀ j, X * R.P j = (x j:ℂ) • R.P j) :
    (gibbs (-H) 1 X).re = ∑ j, x j * prob R j := by
  conv_lhs => rw [← Matrix.mul_one X,← R.total,Finset.mul_sum,gibbs_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hx,gibbs_smul,Complex.re_ofReal_mul,prob]

end Gaps

end Kpz.Ballistic
