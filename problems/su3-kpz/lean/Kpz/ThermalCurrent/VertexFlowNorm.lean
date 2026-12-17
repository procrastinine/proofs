import Kpz.ThermalCurrent.VertexTrotter

/-!
# Operator norm comparisons up to a scalar phase
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable {U V Z W : Matrix τ τ ℂ} {z : ℂ}
    {n : ℕ} {F : Fin n → Matrix τ τ ℂ} {ε : ℝ}

omit [Fintype τ] [DecidableEq τ] in
theorem skew_sum (hz : ∀ i, (F i)ᴴ = -F i) (S : Finset (Fin n)) :
    (∑ i ∈ S, F i)ᴴ = -(∑ i ∈ S, F i) := by
  simp only [conjTranspose_sum,hz,Finset.sum_neg_distrib]

theorem comm_sum_bound {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (hc : ∀ i j, i ≠ j → ‖adM (F j) (F i)‖ ≤ ε) :
    ‖adM (∑ j ∈ S, F j) (F i)‖ ≤ S.card * ε := by
  rw [ad_skew,norm_neg,map_sum]
  have he : (S.card:ℝ)*ε = ∑ _ ∈ S, ε := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [he]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [ad_skew,norm_neg]
  exact hc i j (fun h => hi (h ▸ hj))

theorem unit_mul_diff (hV : ‖V‖ = 1) (hZ : ‖Z‖ = 1) :
    ‖U*V-Z*W‖ ≤ ‖U-Z‖ + ‖V-W‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z*V) _).trans ?_
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact add_le_add ((norm_mul_le ..).trans_eq (by rw [hV,mul_one]))
    ((norm_mul_le ..).trans_eq (by rw [hZ,one_mul]))

theorem unit_conj_diff (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (X : Matrix τ τ ℂ) :
    ‖Uᴴ*X*U-Vᴴ*X*V‖ ≤ 2*‖X‖*‖U-V‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Vᴴ*X*U) _).trans ?_
  rw [← Matrix.sub_mul,← Matrix.sub_mul,← Matrix.mul_sub,← conjTranspose_sub]
  refine (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_
  rw [hu,mul_one]
  refine (add_le_add (norm_mul_le ..)
    (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))).trans_eq ?_
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose,hv]
  ring

theorem phase_conj (hz : ‖z‖ = 1) (U X : Matrix τ τ ℂ) :
    (z • U)ᴴ * X * (z • U) = Uᴴ * X * U := by
  rw [conjTranspose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.star_def,Complex.conj_mul',hz]
  simp

variable [Nonempty τ]

theorem unit_phase_flow (hz : ‖z‖ = 1) (hZ : Zᴴ = -Z) :
    ‖z • flow Z 1‖ = 1 := by rw [norm_smul,hz,norm_flow hZ,one_mul]

end Kpz.ThermalCurrent.Turn
