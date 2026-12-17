import Kpz.ModeExclusion.PulseComparison
import Kpz.Transport.CutFourier

/-!
# Spatial grids of a fixed number of translates

Changing the lattice spacing by the square root of the stride
identifies the angular arguments at every pair of mesh points.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}

open Finset

def meshWeight (m j : ℕ) (k : ℝ) :=
  ‖∑ i ∈ range m, Abel.phase k ^ (i*j)‖^2 / (m:ℝ)^2

lemma mesh_nonneg (m j : ℕ) (k : ℝ) : 0 ≤ meshWeight m j k := by
  unfold meshWeight
  positivity

lemma mesh_le (m j : ℕ) (k : ℝ) : meshWeight m j k ≤ 1 := by
  have h : ‖∑ i ∈ range m, Abel.phase k ^ (i*j)‖ ≤ (m:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [Abel.phase,Kpz.Setting.norm_ph]
  unfold meshWeight
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

lemma phase_nat (k : ℝ) (i : ℕ) :
    Abel.phase k ^ i = Kpz.Fibre.ph k (-(i:ℤ)) := by
  rw [Abel.phase_exp,←Complex.exp_nat_mul,Kpz.Fibre.ph]
  congr 1
  push_cast
  ring

lemma mesh_factor (k : ℝ) (j i l : ℕ) :
    (Abel.phase k ^ (i*j)*conj (Abel.phase k ^ (l*j))).re =
      cos (((l:ℝ)-i)*j*k) := by
  rw [phase_nat,phase_nat,Kpz.Fibre.conj_ph,←Kpz.Fibre.ph_add,neg_neg,Kpz.Fibre.ph]
  have he : (k:ℂ) * ((-((i*j:ℕ):ℤ)+((l*j:ℕ):ℤ):ℤ):ℂ) =
      Complex.ofReal (((l:ℝ)-i)*j*k) := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

lemma mesh_cos (m j : ℕ) (k : ℝ) :
    meshWeight m j k =
      (∑ i ∈ range m, ∑ l ∈ range m, cos (((l:ℝ)-i)*j*k))/(m:ℝ)^2 := by
  have he (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  unfold meshWeight
  rw [he,map_sum,Finset.sum_mul_sum]
  simp only [Complex.re_sum,mesh_factor]

lemma mesh_measurable (m j : ℕ) : Measurable (meshWeight m j) := by
  simp_rw [funext (mesh_cos m j)]
  fun_prop

lemma mesh_integral (m : ℕ) :
    (∫ k, meshWeight m 1 k ∂brillouin) = (m:ℝ)⁻¹ := by
  have hi (i l : ℕ) : Integrable (fun k => cos (((l:ℝ)-i)*1*k)) brillouin :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun k => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have he (i l : ℕ) : (∫ k, cos (((l:ℝ)-i)*1*k) ∂brillouin) =
      if l = i then (1:ℝ) else 0 := by
    simpa [sub_eq_zero] using brillouin_cos_int ((l:ℤ)-i)
  simp_rw [mesh_cos m 1,Nat.cast_one]
  rw [integral_div,integral_finsetSum (range m) (fun i _ => integrable_finsetSum (range m) (fun l _ => hi i l))]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l),he]
  simp only [Finset.sum_ite_eq',sum_boole,Finset.filter_mem_eq_inter,Finset.inter_self,card_range]
  by_cases hm : m = 0
  · simp [hm]
  · field_simp

end Kpz.ModeExclusion
