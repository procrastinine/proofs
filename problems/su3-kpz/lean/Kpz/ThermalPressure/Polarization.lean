import Kpz.ThermalPressure.Tensor
import Kpz.LaxFamily.PermAux

/-!
# Contraction of the quadratic pressure coefficient
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {β ι : Type} [Fintype β] [DecidableEq β] [Nonempty β] [Fintype ι]

lemma first_orthogonal (H : Mat β) {X : Mat (α × β)} (hx : ptrA X = 0) :
    ntr (deriv (exponent (siteHom α β H) X) 0) = 0 := by
  refine tendsto_nhds_unique ((ntrL (α × β)).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
    (exp_derivatives (siteHom α β H) X).1) ?_
  exact tendsto_const_nhds.congr (fun n => (first_zero hx H n).symm)

lemma second_orthogonal [DecidableEq ι] (H : Mat β) {T : ι → Mat α}
    {r : ℂ} (ht : ∀ i j, ntr (T i * T j) = if i = j then r else 0) (X : ι → Mat β) :
    ntr (secondCoeff (exponent (siteHom α β H) (coupled T X))) =
      r * ∑ i, ntr (secondCoeff (exponent H (X i))) := by
  have hf := ((ntrL (α × β)).toContinuousLinearMap.continuous.tendsto _).comp
    (exp_derivatives (siteHom α β H) (coupled T X)).2
  have hg := (tendsto_finsetSum Finset.univ fun i _ =>
    ((ntrL β).toContinuousLinearMap.continuous.tendsto _).comp
      (exp_derivatives H (X i)).2).const_mul r
  exact tendsto_nhds_unique hf (hg.congr fun n => (second_trace ht X H n).symm)

def generating (H X : Mat α) (z : ℂ) :=
  ntr (exponent H X z) / ntr (NormedSpace.exp H)

omit [Nonempty α] in
lemma generating_two (H X : Mat α) :
    FirstTwo (generating H X)
      (ntr (deriv (exponent H X) 0) / ntr (NormedSpace.exp H))
      (ntr (secondCoeff (exponent H X)) / ntr (NormedSpace.exp H)) := by
  let L := (ntr (NormedSpace.exp H))⁻¹ • (ntrL α).toContinuousLinearMap
  have he (M : Mat α) : L M = ntr M / ntr (NormedSpace.exp H) := by
    change _ * ntr M = _
    rw [div_eq_inv_mul]
  have hh := (exponent_two H X).map L
  simp only [he] at hh
  exact hh

omit [Nonempty α] in
lemma generating_second (H X : Mat α) :
    secondCoeff (generating H X) =
    ntr (secondCoeff (exponent H X)) / ntr (NormedSpace.exp H) := by
  rw [secondCoeff,(generating_two _ _).quadratic,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma generating_zero (H : Mat β) {X : Mat (α × β)} (hx : ptrA X = 0) :
    deriv (generating (siteHom α β H) X) 0 = 0 := by
  rw [(generating_two _ _).linear,first_orthogonal H hx,zero_div]

lemma ntr_exp_site (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (H : Mat β) :
    ntr (NormedSpace.exp (siteHom α β H)) = ntr (NormedSpace.exp H) := by
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (siteHom α β)
    (siteHom α β).toLinearMap.continuous_of_finiteDimensional H
    ((NormedSpace.expSeries_radius_eq_top ℂ (Mat β)).symm ▸ edist_lt_top _ _)
  rw [← he,ntr_hom]

lemma generating_site (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (H X : Mat β) :
    generating (siteHom α β H) (siteHom α β X) = generating H X := by
  ext z
  simp only [generating,exponent,←map_smul,←map_add,ntr_exp_site]

lemma generating_tensor [DecidableEq ι] (H : Mat β) {T : ι → Mat α}
    {r : ℂ} (ht : ∀ i j, ntr (T i * T j) = if i = j then r else 0) (X : ι → Mat β) :
    secondCoeff (generating (siteHom α β H) (coupled T X)) =
      r * ∑ i, secondCoeff (generating H (X i)) := by
  have hm : ntr (NormedSpace.exp (siteHom α β H)) = ntr (NormedSpace.exp H) := by
    exact ntr_exp_site α H
  simp only [generating_second,hm,second_orthogonal H ht,←Finset.sum_div,mul_div_assoc]

end Kpz.ThermalPressure
