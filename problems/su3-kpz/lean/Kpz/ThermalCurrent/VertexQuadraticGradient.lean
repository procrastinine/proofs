import Kpz.ThermalCurrent.VertexQuadraticSize

/-!
# Commutators with the cubic polynomial in the auxiliary spin

For the commutator with a test matrix, the derivative of the cubic
has size comparable to the square of the width. The physical spin
lets us differentiate the linear term without a factor of the width.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir
open Kpz.ThermalTransport.Auxiliary Kpz.Profile.Scatter.Gap

variable [Nonempty α] [NeZero d]

omit [Nonempty α] in
theorem coupling_hn (V : Rep G (Fin d)) (M : Fin N → Mat α) :
    hn (coupling V M)^2 = (d*V.cT)*∑ b, hn (M b)^2 := by
  have ht (a b : Fin N) : trace (V.T a * V.T b) =
      if a = b then (d:ℂ)*V.cT else 0 := by
    have hu := V.trace_orth a b
    rw [ntr,Fintype.card_fin] at hu
    have hz : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    rw [← mul_inv_cancel_left₀ hz (trace _),hu,mul_ite,mul_zero]
  rw [hn_sq]
  simp only [coupling,conjTranspose_sum,conjTranspose_kronecker,V.herm,Finset.sum_mul,
    Finset.mul_sum,← mul_kronecker_mul,Matrix.trace_sum,Matrix.trace_kronecker,ht,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hn_sq,← Complex.ofReal_natCast,← Complex.ofReal_mul,mul_comm (trace _) _,Complex.re_ofReal_mul]

omit [Nonempty α] [NeZero d] in
lemma ad_coupling (M : Fin N → Mat α) (Z : Mat α) :
    adM (coupling V M) (Z ⊗ₖ 1) = coupling V (fun b => adM (M b) Z) := by
  simp only [ad_apply,coupling,Finset.sum_mul,Finset.mul_sum,sub_kron,
    ← mul_kronecker_mul,Finset.sum_sub_distrib,one_mul,mul_one]

omit [Nonempty α] in
theorem W_energy (Z : Mat α) :
    hn (adM (Z ⊗ₖ 1) P.W)^2 = (d*V.cT) * energy P.T Z := by
  rw [ad_skew,hn_neg,P.shifted_ad]
  exact coupling_hn V _

omit [Nonempty α] in
theorem ad_energy (a : Fin N) (Z : Mat α) :
    hn (adM (Z ⊗ₖ 1) (adM P.Y (P.J a ⊗ₖ 1)))^2 =
      (d*V.cT) * ∑ b, hn (adM (adM (P.J b) (P.J a)) Z)^2 := by
  unfold Y
  rw [ad_coupling,ad_skew,hn_neg,ad_coupling,coupling_hn]

lemma C_derivative (Z : PairM α (Fin d)) :
    hn (adM Z P.C) ≤ width s h * hn (adM Z P.W) := by
  have h0 : adM Z 1 = 0 := by simp [ad_apply]
  rw [C,map_sub,map_smul,map_smul,h0,smul_zero,zero_sub,hn_neg,hn_smul,sq,ad_mul,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  have hm := (hn_add_le (adM Z P.W * P.W) (P.W * adM Z P.W)).trans
    (add_le_add (right_hn _ _) (left_hn _ _))
  nlinarith [mul_le_mul_of_nonneg_right P.norm_W (hn_nonneg (adM Z P.W))]

lemma D_derivative (a : Fin N) (Z : Mat α) :
    hn (adM (Z ⊗ₖ 1) (P.D a)) ≤ 2*‖V.T a‖ * hn (adM (Z ⊗ₖ 1) P.W) := by
  have hc : (Z ⊗ₖ 1) * siteR V a = siteR V a * (Z ⊗ₖ 1) := by
    simp only [siteR,← mul_kronecker_mul,one_mul,mul_one]
  rw [P.D_site,ad_comm hc,ad_apply (siteR V a)]
  have hv : ‖siteR (ι:=α) V a‖ ≤ ‖V.T a‖ := norm_siteHom _ _
  refine (sub_hn _ _).trans ((add_le_add (left_hn _ _) (right_hn _ _)).trans ?_)
  rw [mul_comm _ ‖siteR (ι:=α) V a‖,← two_mul,mul_assoc]
  gcongr
  exact hn_nonneg _

private lemma anticommutator_hn (Z A B : Mat α) :
    hn (adM Z ((-(1/2):ℂ) • (A*B+B*A))) ≤
      ‖A‖ * hn (adM Z B) + ‖B‖ * hn (adM Z A) := by
  rw [map_smul,hn_smul,norm_neg,show ‖(1/2:ℂ)‖ = 1/2 by norm_num,map_add,ad_mul,ad_mul]
  have he := (hn_add_le (adM Z A * B + A * adM Z B) (adM Z B * A + B * adM Z A)).trans
    (add_le_add ((hn_add_le _ _).trans (add_le_add (right_hn _ _) (left_hn _ _)))
      ((hn_add_le _ _).trans (add_le_add (right_hn _ _) (left_hn _ _))))
  linarith

theorem cubic_hn (a : Fin N) (Z : Mat α) :
    hn (adM (Z ⊗ₖ 1) (adM P.Y (P.J a ⊗ₖ 1))) ≤
      (5/2)*‖V.T a‖*(width s h)^2 * hn (adM (Z ⊗ₖ 1) P.W) := by
  rw [P.cubic]
  refine (anticommutator_hn _ _ _).trans ?_
  refine (add_le_add (mul_le_mul P.norm_C (P.D_derivative a Z) (hn_nonneg _) (by positivity))
    (mul_le_mul (P.norm_D a) (P.C_derivative (Z ⊗ₖ 1)) (hn_nonneg _)
      (mul_nonneg (by positivity) (width_pos _ P.pos).le))).trans_eq ?_
  ring

theorem cubic_gradient (hv : 0 < V.cT) (a : Fin N) (Z : Mat α) :
    ∑ b, hn (adM (adM (P.J b) (P.J a)) Z)^2 ≤
      ((5/2)*‖V.T a‖*(width s h)^2)^2 * energy P.T Z := by
  have he := pow_le_pow_left₀ (hn_nonneg _) (P.cubic_hn a Z) 2
  rw [P.ad_energy,mul_pow,P.W_energy,mul_left_comm _ ((d:ℝ)*V.cT) (Casimir.energy _ _)] at he
  exact le_of_mul_le_mul_left he
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) hv)

end Quadratic
end Kpz.ThermalCurrent
