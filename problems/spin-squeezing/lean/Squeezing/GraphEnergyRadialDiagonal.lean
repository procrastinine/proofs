module

public import Squeezing.GraphEnergyRadialPressure

@[expose] public section

/-!
# Thermal averages of absolute diagonal matrix elements
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField HybridGibbs Sharp Layer.Thermal
variable {P : Mat N} {u v c a s t m : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

variable [Nonempty ι] {D : Op N} {K : ℝ}

theorem partition_floor (h : Regular P 0) (hm : Phase u m)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i) :
    Real.exp (N*pressure u m) ≤ partition g (-1) := by
  obtain ⟨d,hd⟩ := hm.product_trial h v
  change d.entropy + _ = _ at hd
  rw [←Real.le_log_iff_exp_le (partition_pos _ _)]
  have hh := d.variational hg (-1)
  unfold MeanField.coupling at hh
  linarith only [hh,hd]

theorem diagonal_jensen {F : ι → ℝ} {K : ℝ}
    (hf : ∑ i, Real.exp (g i + F i) ≤ Real.exp K * partition g (-1)) :
    ∑ i, law g (-1) i * F i ≤ K := by
  apply Real.exp_le_exp.mp
  refine (convexOn_exp.map_sum_le (p:=F) (fun i _ => (law_pos g (-1) i).le)
    (sum_law g (-1)) (fun _ _ => Set.mem_univ _)).trans ?_
  simp only [smul_eq_mul,law,boltzmann,neg_neg,one_mul,div_mul_eq_mul_div,←Finset.sum_div,
    ←Real.exp_add]
  exact (div_le_iff₀ (partition_pos g (-1))).mpr hf

theorem diagonal_trace (h : Regular P 0) (hm : Phase u m)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hs : D.toLinearMap.IsSymmetric)
    (hc : Capped (coupling P u v + (t:ℂ) • D) (N*pressure u m + K)) :
    ∑ i, Real.exp (g i + t * expval D (b i)) ≤ Real.exp K * partition g (-1) := by
  have he := hc.trace ((generator_sym _ _ _).add (scalar_symmetric hs t)) b
  simp only [form_add,expval_rsmul,level_expval _ _ _ (b.norm_eq_one _) (hg _)] at he
  rw [add_comm,Real.exp_add] at he
  exact he.trans (mul_le_mul_of_nonneg_left (partition_floor h hm hg) (Real.exp_pos _).le)

theorem diagonal_mean (h : Regular P 0) (hm : Phase u m)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hs : D.toLinearMap.IsSymmetric) (ht : 0 < t)
    (hc : Capped (coupling P u v + (t:ℂ) • D) (N*pressure u m + K)) :
    ∑ i, law g (-1) i * expval D (b i) ≤ K / t := by
  rw [le_div_iff₀ ht,mul_comm _ t]
  have hh := diagonal_jensen (diagonal_trace h hm hg hs hc)
  simpa only [mul_left_comm (law g (-1) _) t,←Finset.mul_sum] using hh

theorem diagonal_abs (h : Regular P 0) (hm : Phase u m)
    (hg : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hs : D.toLinearMap.IsSymmetric) (ht : 0 < t)
    (hp : Capped (coupling P u v + (t:ℂ) • D) (N*pressure u m + K))
    (hn : Capped (coupling P u v + ((-t:ℝ):ℂ) • D) (N*pressure u m + K)) :
    ∑ i, law g (-1) i * |expval D (b i)| ≤ (K+Real.log 2) / t := by
  have hx (x z : ℝ) :
      Real.exp (x+t*|z|) ≤ Real.exp (x+t*z)+Real.exp (x+ -t*z) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hz,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hx (g i) (expval D (b i))
  rw [Finset.sum_add_distrib] at he
  have hu := he.trans (add_le_add (diagonal_trace h hm hg hs hp) (diagonal_trace h hm hg hs hn))
  have hh := diagonal_jensen (K:=K+Real.log 2) (hu.trans_eq (by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    ring))
  rw [le_div_iff₀ ht,mul_comm _ t]
  simpa only [mul_left_comm (law g (-1) _) t,←Finset.mul_sum] using hh


end Squeezing.GraphEnergy.Radial
