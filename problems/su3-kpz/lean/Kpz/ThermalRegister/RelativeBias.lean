import Kpz.ThermalRegister.CutMetric
import Kpz.ThermalTransport.TrainCost

/-!
# A small boundary perturbation in a Gibbs pairing

Conjugating the perturbation by the unperturbed Hamiltonian for half
the imaginary-time interval controls the relative Gibbs weights.
This gives a bilinear estimate in the original Gibbs norm, even for
tests with large operator norm.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (H K X Y : Matrix ι ι ℂ) (θ β : ℝ)

lemma derivative_relative (t : ℝ) :
    HasDerivAt (relative H K) (imaginary H t (H-K) * relative H K t) t := by
  refine ((hasDerivAt_weight_neg H t).mul (hasDerivAt_weight K t)).congr_deriv ?_
  have hk := (commute_weight K t (Commute.refl K)).eq
  rw [imaginary,relative,Matrix.mul_assoc _ (weight H t),
    ← Matrix.mul_assoc (weight H t),weight_mul_neg,Matrix.one_mul]
  rw [Matrix.mul_neg,hk,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,sub_eq_add_neg,
    Matrix.mul_assoc _ K]

lemma relative_bias [Nonempty ι] {C : ℝ} (hc : 0 ≤ C)
    (hcj : ∀ t : ℝ, |t| ≤ |θ| → ‖imaginary H t (H-K)‖ ≤ C) :
    ‖relative H K θ - 1‖ ≤ Real.exp (|θ| * C) - 1 := by
  let L := |θ| * C
  let f (t : ℝ) := relative H K (t*θ) - 1
  let g (t : ℝ) := θ • (imaginary H (t*θ) (H-K) * relative H K (t*θ))
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h : HasDerivAt (fun t : ℝ => t*θ) θ t := by
      simpa using (hasDerivAt_id' t).mul_const θ
    exact ((derivative_relative H K (t*θ)).scomp t h).sub_const 1
  have hk (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖g t‖ ≤ L * ‖f t‖ + L := by
    have hθ : |t*θ| ≤ |θ| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
    have hr : ‖relative H K (t*θ)‖ ≤ ‖f t‖ + 1 :=
      (norm_le_norm_sub_add _ 1).trans (add_le_add le_rfl norm_one.le)
    unfold g
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hcj _ hθ) hr (norm_nonneg _) hc)) (abs_nonneg _)).trans_eq ?_
    unfold L
    ring
  have h₀ : ‖f 0‖ ≤ 0 := by simp [f,relative]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) h₀ hk 1 ⟨zero_le_one,le_rfl⟩
  have he : gronwallBound 0 L L 1 = Real.exp L - 1 := by
    by_cases hz : L = 0
    · simp [hz,gronwallBound_K0]
    · simp [gronwallBound_of_K_ne_0 hz,div_self hz]
  rw [sub_zero,he] at h
  simpa only [f,one_mul] using h

lemma relative_square (hh : Hᴴ = H) (hk : Kᴴ = K) :
    imaginary H (β/2) (relative H K β - 1)ᴴ =
      relative H K (β/2) * (relative H K (β/2))ᴴ - 1 := by
  have hw : weight H (-β) * weight H (β/2) = weight H (-(β/2)) := by
    rw [← weight_add,show -β+β/2 = -(β/2) by ring]
  simp only [imaginary,relative,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    weight_conjTranspose _ _ hh,weight_conjTranspose _ _ hk,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc,
    hw,weight_neg_mul]
  rw [← Matrix.mul_assoc (weight K (β/2)),← weight_add,add_halves]

lemma modular_bias [Nonempty ι] (hh : Hᴴ = H) (hk : Kᴴ = K)
    {C : ℝ} (hc : 0 ≤ C) (hcj : ∀ t : ℝ, |t| ≤ |β/2| → ‖imaginary H t (H-K)‖ ≤ C) :
    ‖imaginary H (β/2) (relative H K β - 1)ᴴ‖ ≤ Real.exp (|β| * C) - 1 := by
  let A := relative H K (β/2)
  let r := Real.exp (|β/2| * C)
  have hb : ‖A - 1‖ ≤ r-1 := relative_bias H K _ hc hcj
  have ha := (norm_le_norm_sub_add A 1).trans (add_le_add hb norm_one.le)
  rw [sub_add_cancel] at ha
  have hs : A*Aᴴ - 1 = (A-1)*Aᴴ + (Aᴴ-1) := by
    rw [Matrix.sub_mul,Matrix.one_mul]
    abel
  have ht : ‖Aᴴ - 1‖ ≤ r-1 := by
    simpa only [conjTranspose_sub,conjTranspose_one] using
      (Matrix.l2_opNorm_conjTranspose (A-1)).trans_le hb
  rw [relative_square H K β hh hk,hs]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hb ((Matrix.l2_opNorm_conjTranspose A).trans_le ha) (norm_nonneg _)
      ((norm_nonneg _).trans hb))) ht).trans_eq ?_)
  have he : r*r = Real.exp (|β| * C) := by
    unfold r
    rw [← Real.exp_add,abs_div,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    congr 1
    ring
  rw [← he]
  ring

variable [Nonempty ι]

lemma insertion_pair (hh : Hᴴ = H) (D : Matrix ι ι ℂ) :
    ‖gibbs H β (D * (Yᴴ*X))‖ ≤
      ‖imaginary H (β/2) Dᴴ‖ * (thermalNorm H β Y * thermalNorm H β X) := by
  have h := thermalNorm_pair H β (Y * Dᴴ) X hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at h
  rw [← mul_assoc ‖imaginary H (β/2) Dᴴ‖]
  exact h.trans (mul_le_mul_of_nonneg_right (thermalNorm_right H β Y Dᴴ hh)
    (thermalNorm_nonneg H β X))

theorem gibbs_pair_change (hh : Hᴴ = H) (hk : Kᴴ = K)
    {C : ℝ} (hc : 0 ≤ C) (hcj : ∀ t : ℝ, |t| ≤ |β/2| → ‖imaginary H t (H-K)‖ ≤ C) :
    ‖gibbs K β (Yᴴ*X) - gibbs H β (Yᴴ*X)‖ ≤
      2 * ‖gibbs K β (relative K H β)‖ * (Real.exp (|β| * C) - 1) *
        (thermalNorm H β Y * thermalNorm H β X) := by
  let E := relative H K β - 1
  let r := ‖imaginary H (β/2) Eᴴ‖
  have ha : ‖gibbs H β E‖ ≤ r := by
    have h := insertion_pair H 1 1 β hh E
    rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_right (thermalNorm_nonneg _ _ _)
        ((thermalNorm_le _ _ _ hh).trans norm_one.le)).trans
        ((thermalNorm_le _ _ _ hh).trans norm_one.le)))
  have he : connected H β (relative H K β) (Yᴴ*X) = connected H β E (Yᴴ*X) := by
    rw [connected,connected,show E = relative H K β - 1 from rfl,Matrix.sub_mul,
      Matrix.one_mul,gibbs_sub,gibbs_sub,gibbs_one _ _ hh]
    ring
  have hε := modular_bias H K β hh hk hc hcj
  rw [change _ _ _ _ hh hk,he,connected,norm_mul]
  have hp := mul_le_mul ha (thermalNorm_pair H β Y X hh) (norm_nonneg _) (norm_nonneg _)
  rw [← norm_mul] at hp
  have hu := (norm_sub_le _ _).trans (add_le_add (insertion_pair H X Y β hh E) hp)
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  simp only [r] at *
  rw [← two_mul]
  have hb := thermalNorm_nonneg H β Y
  have hx := thermalNorm_nonneg H β X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hε (by positivity))
    (mul_nonneg hb hx))
  exact le_of_eq (by ring)

end Kpz.ThermalTransport.Auxiliary
