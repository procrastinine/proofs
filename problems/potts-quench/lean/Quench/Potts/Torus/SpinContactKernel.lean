module

public import Quench.Potts.Torus.SpinContactAverage
public import Quench.Potts.Marks.Sample
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spatial factors in the spin block

A frequency small compared to the inverse block length has a
uniformly positive weight. For an upper bound at equal times it
is useful to express the same weight by real spatial correlations.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.SpinTorus

open Heat

variable {j : ℕ} {ω : ℂ} {θ : ℝ}

def blockWeight (j : ℕ) (ω : ℂ) := ‖∑ a ∈ range j, ω^a‖^2 / (j:ℝ)^2

theorem blockWeight_nonneg (j : ℕ) (ω : ℂ) : 0 ≤ blockWeight j ω :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem blockWeight_le (hj : 0 < j) (hω : ‖ω‖ = 1) : blockWeight j ω ≤ 1 := by
  rw [blockWeight,div_le_one (by positivity),sq_le_sq₀ (norm_nonneg _) (by positivity)]
  exact (norm_sum_le _ _).trans_eq (by simp [hω])

theorem blockWeight_lower (hj : 0 < j) (hθ : (j:ℝ)*|θ| ≤ 1/2) :
    1/4 ≤ blockWeight j (Complex.exp (θ * Complex.I)) := by
  let ω := Complex.exp (θ * Complex.I)
  have hx (a : ℕ) (ha : a ∈ range j) : ‖ω^a-1‖ ≤ 1/2 := by
    unfold ω
    rw [← Complex.exp_nat_mul,
      show (a:ℂ)*(θ*Complex.I) = Complex.I * (↑((a:ℝ)*θ):ℂ) by push_cast;ring]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp ha).le) (abs_nonneg _)) hθ
  have h := (norm_sum_le _ _).trans (sum_le_sum (s := range j) hx)
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have ht := (norm_sub_norm_le (j:ℂ) (∑ a ∈ range j, ω^a)).trans
    ((norm_sub_rev _ _).trans_le h)
  rw [Complex.norm_natCast] at ht
  rw [blockWeight,le_div_iff₀ (by positivity)]
  change (1:ℝ)/4 * (j:ℝ)^2 ≤ ‖∑ a ∈ range j, ω^a‖^2
  rw [show (1:ℝ)/4 * (j:ℝ)^2 = ((j:ℝ)/2)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem blockWeight_pair (hω : ‖ω‖ = 1) (a b : Fin j) :
    (ω^a.val * star (ω^b.val)).re = (star (ω^(distance a b))).re := by
  have h (k : ℕ) : ω^k * star (ω^k) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hω,one_pow]
    norm_num
  rcases le_total a.val b.val with hab|hab
  · have he : ω^b.val = ω^(b.val-a.val) * ω^a.val := by
      rw [← pow_add,Nat.sub_add_cancel hab]
    rw [distance,Nat.sub_eq_zero_of_le hab,zero_add,he,star_mul,← mul_assoc,h,one_mul]
  rw [distance,Nat.sub_eq_zero_of_le hab,add_zero]
  have he : ω^a.val = ω^(a.val-b.val) * ω^b.val := by
    rw [← pow_add,Nat.sub_add_cancel hab]
  rw [he,mul_assoc,h,mul_one]
  rw [Complex.star_def,Complex.conj_re]

theorem blockWeight_sum (hω : ‖ω‖ = 1) :
    blockWeight j ω = Heat.window j j (fun t _ => (star (ω^t)).re) := by
  have he : ((∑ a : Fin j, ω^a.val) * star (∑ a : Fin j, ω^a.val)).re =
      ‖∑ a ∈ range j, ω^a‖^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ω^a),Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [blockWeight,← he,Heat.window]
  simp only [star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,blockWeight_pair hω,
    intervalMean]
  simp only [← Finset.mul_sum,div_eq_mul_inv,sq]
  rw [sum_comm]
  ring

end Quench.Potts.SpinTorus
end
