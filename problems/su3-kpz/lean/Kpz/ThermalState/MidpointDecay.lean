import Kpz.ThermalState.Oscillation

/-!
# Exponential clustering in the midpoint pairing

Subtracting the thermal mean from a Hermitian observable and scaling
by twice its norm gives a perturbation of the identity with spectrum
in the positive half-line. Applying the oscillation estimate to this
test and the identity bounds its connected correlation.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- Connected correlation with half of the Gibbs weight on either side. -/
def midCov (H : Obs d n) (β : ℝ) (A B : Obs d n) :=
  midpoint H β A B - gibbs H β A * gibbs H β B

variable {a b k : ℕ} {M β : ℝ} {H : ℕ → Obs d n} {A W : Obs d n}

omit [NeZero d] in
theorem midCov_sub (H : Obs d n) (β : ℝ) (X Y W : Obs d n) :
    midCov H β (X-Y) W = midCov H β X W - midCov H β Y W := by
  rw [midCov, midCov, midCov, midpoint_sub, gibbs_sub, sub_mul]
  abel

omit [NeZero d] in
theorem midCov_add (H : Obs d n) (β : ℝ) (X Y W : Obs d n) :
    midCov H β (X+Y) W = midCov H β X W + midCov H β Y W := by
  rw [midCov, midCov, midCov, midpoint_add, gibbs_add, add_mul]
  abel

omit [NeZero d] in
theorem midCov_smul (H : Obs d n) (β : ℝ) (X W : Obs d n) (z : ℂ) :
    midCov H β (z • X) W = z * midCov H β X W := by
  rw [midCov, midCov, midpoint_smul, gibbs_smul, mul_sub, mul_assoc]

theorem norm_centered_le (H : Obs d n) (β : ℝ) (hH : Hᴴ = H) (X : Obs d n) :
    ‖centered H β X‖ ≤ 2 * ‖X‖ := by
  rw [centered, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, norm_one, mul_one]
  exact norm_gibbs_le H X β hH

theorem norm_midCov (H : Obs d n) (β : ℝ) (hH : Hᴴ = H) (X W : Obs d n) :
    ‖midCov H β X W‖ ≤ 2 * ‖X‖ * ‖W‖ := by
  rw [midCov, two_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_midpoint _ _ _ _ hH) ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_gibbs_le _ _ _ hH) (norm_gibbs_le _ _ _ hH)
    (norm_nonneg _) (norm_nonneg _)

private theorem normalized_test {T : Obs d n} (hT : Tᴴ = T) (hm : 1 ≤ M) (ha : Before a A)
    (hh : Aᴴ = A) (hn : 0 < ‖A‖) :
    LeftTest T β M a ((2*‖A‖)⁻¹ • centered T β A + 1) := by
  have hc := gibbs_ofReal hT β hh
  have hp : (centered T β A)ᴴ = centered T β A := by
    have hz : star (gibbs T β A) = gibbs T β A := by
      conv_lhs => rw [← hc, Complex.star_def, Complex.conj_ofReal]
      exact hc
    rw [centered, conjTranspose_sub, hh, conjTranspose_smul, hz, conjTranspose_one]
  have hh' : ((2*‖A‖)⁻¹ • centered T β A)ᴴ = (2*‖A‖)⁻¹ • centered T β A := by
    rw [conjTranspose_smul, star_trivial, hp]
  have hn' : ‖(2*‖A‖)⁻¹ • centered T β A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact norm_centered_le _ _ hT _
  refine ⟨((ha.centered _ _).real _).add Avoid.one, ?_, ?_, ?_⟩
  · have hl := lower_of_norm hh' hn'
    rw [one_smul] at hl
    simpa only [sub_neg_eq_add] using sub_nonneg.mpr hl
  · refine (norm_add_le _ _).trans ((add_le_add hn' norm_one.le).trans ?_)
    linarith [testBound_ge hm]
  · rw [gibbs_add, gibbs_real_smul, centered, gibbs_sub, gibbs_smul,
      gibbs_one _ _ hT, mul_one, sub_self, mul_zero, zero_add]

namespace Buffer
variable (B : Buffer M) (U : Cuts H β M)
include U

theorem midCov_hermitian (hw : After b W) (hb : b ≤ n) (hk : k ≤ a)
    (ha : Before a A) (hh : Aᴴ = A) :
    ‖midCov (H k) β A W‖ * B.q^(b-a) ≤ 2 * B.amplitude * ‖A‖ * ‖W‖ := by
  have hT := U.herm k
  by_cases hz : A = 0
  · subst A
    rw [norm_zero, mul_zero, zero_mul]
    exact (mul_le_mul_of_nonneg_right (norm_midCov _ _ hT _ _) (pow_nonneg B.qpos.le _)).trans
      (by simp)
  have hn := norm_pos_iff.mpr hz
  have hs := B.oscillation U hw hb hk (normalized_test hT B.one_le ha hh hn)
    (LeftTest.one hT B.one_le a)
  rw [add_sub_cancel_right, midpoint_real_smul, centered, midpoint_sub, midpoint_smul,
    midpoint_one_left, ← midCov, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_le_iff₀ (by positivity)] at hs
  exact hs.trans_eq (by ring)

theorem midCov_decay (hw : After b W) (hb : b ≤ n) (hk : k ≤ a) (ha : Before a A) :
    ‖midCov (H k) β A W‖ * B.q^(b-a) ≤ 4 * B.amplitude * ‖A‖ * ‖W‖ := by
  have h₁ : (A+Aᴴ)ᴴ = A+Aᴴ := by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have h₂ : (Complex.I • (A-Aᴴ))ᴴ = Complex.I • (A-Aᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_conjTranspose, ← neg_sub, neg_smul, smul_neg, neg_neg]
  have hp := B.midCov_hermitian U hw hb hk (ha.add ha.adjoint) h₁
  have hq := B.midCov_hermitian U hw hb hk ((ha.sub ha.adjoint).smul _) h₂
  rw [midCov_add] at hp
  rw [midCov_smul, midCov_sub, norm_mul, Complex.norm_I, one_mul,
    norm_smul, Complex.norm_I, one_mul] at hq
  have hz (z w : ℂ) : 2 * ‖z‖ ≤ ‖z+w‖ + ‖z-w‖ := by
    have ht := norm_add_le (z+w) (z-w)
    rw [show z+w+(z-w) = (2:ℂ)*z by ring, norm_mul, Complex.norm_ofNat] at ht
    exact ht
  have hbound := (mul_le_mul_of_nonneg_right
    (hz (midCov (H k) β A W) (midCov (H k) β Aᴴ W)) (pow_nonneg B.qpos.le (b-a)))
  rw [add_mul] at hbound
  have hpos := B.amplitude_pos
  have hsum : ‖A+Aᴴ‖ ≤ 2*‖A‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, two_mul]
  have hdiff : ‖A-Aᴴ‖ ≤ 2*‖A‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, two_mul]
  have hp' : _ ≤ 2 * B.amplitude * (2*‖A‖) * ‖W‖ := hp.trans (by gcongr)
  have hq' : _ ≤ 2 * B.amplitude * (2*‖A‖) * ‖W‖ := hq.trans (by gcongr)
  linarith

end Buffer
end Kpz.ThermalState
