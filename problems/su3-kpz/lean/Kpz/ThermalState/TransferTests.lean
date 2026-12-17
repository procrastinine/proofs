import Kpz.ThermalState.TransferApprox

/-!
# Extracting a common part from two positive tests

The leading local term of the transfer is uniformly positive. We
write it as a fixed fraction of the identity plus the remaining mass
times a new test. The corrections of successively larger support have
zero mean and can be treated as small multiples of a difference of
two tests.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {M : ℝ}

theorem testBound_ge (hm : 1 ≤ M) : 8 ≤ testBound M :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hm)

theorem testBound_pos (hm : 1 ≤ M) : 0 < testBound M := lt_of_lt_of_le (by norm_num) (testBound_ge hm)

theorem commonMass_pos (hm : 1 ≤ M) : 0 < commonMass M := inv_pos.mpr (testBound_pos hm)

theorem commonMass_small (hm : 1 ≤ M) : commonMass M ≤ 1/8 := by
  rw [commonMass, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (testBound_ge hm)

variable {p a : ℕ} {H R A : Obs d n} {β : ℝ}

theorem LeftTest.one (hH : Hᴴ = H) (hm : 1 ≤ M) (a : ℕ) :
    LeftTest H β M a 1 where
  before := Avoid.one
  nonneg := zero_le_one
  bounded := by rw [norm_one]; exact le_trans (by norm_num) (testBound_ge hm)
  mean := gibbs_one H β hH

namespace LocalCut
variable (U : LocalCut p H R β M)

/-- The residual positive operator after a common mass is removed. -/
def residual (A : Obs d n) (s : ℕ) :=
  (1-commonMass M)⁻¹ • (U.adjusted A s - commonMass M • (1 : Obs d n))

/-- Cost of one more layer of support. -/
def cost (M : ℝ) (r : ℕ) := 2 * transferError M * (1/2)^r

/-- The zero-mean increment shifted by one and put on the unit scale. -/
def increment (A : Obs d n) (r : ℕ) :=
  (cost M r)⁻¹ • (U.adjusted A (r+1) - U.adjusted A r) + (1 : Obs d n)

omit [NeZero d] in
include U in
theorem remaining_pos : 0 < 1 - commonMass M := by linarith [commonMass_small U.one_le]

omit [NeZero d] in
include U in
theorem cost_pos (r : ℕ) : 0 < cost M r := by
  have h := U.error_pos
  unfold cost
  positivity

theorem adjusted_full (hA : LeftTest H β M a A) : U.adjusted A n = U.full A := by
  have hm : gibbs R β (U.full A) = 1 := (U.cut.expectation_transfer A).trans hA.mean
  have hf : U.approx A n = U.full A := by rw [approx, U.piece_full, full]
  rw [adjusted, shift, hf, hm, Complex.one_re, sub_self, zero_smul, add_zero]

theorem adjusted_interval (hA : LeftTest H β M a A) {s : ℕ} (hs : a+s = p)
    (hsmall : transferError M * (1/2)^s ≤ commonMass M) :
    commonMass M • (1 : Obs d n) ≤ U.adjusted A s ∧
      U.adjusted A s ≤ (testBound M / 2) • (1 : Obs d n) := by
  have hm := U.pos
  have hα := commonMass_pos U.one_le
  have ha : a ≤ p := by omega
  have hle : After a (U.piece s) := (U.piece_left s).weaken (by omega)
  have hb := U.cut.order_expectation hm (U.piece_control s) hle hA.before hA.nonneg ha
  let t := (gibbs R β (U.approx A s)).re
  have hh : |1-t| ≤ commonMass M := by
    have he : |1-t| ≤ transferError M / 2 * (1/2)^s := U.shift_le hA s
    linarith
  have hi := abs_le.mp hh
  have ht : (1:ℝ)/2 ≤ t ∧ t ≤ 2 := by constructor <;> linarith [commonMass_small U.one_le]
  have hl : commonMass M ≤ (M^4)⁻¹*t + (1-t) := by
    have he : (M^4)⁻¹ = 8 * commonMass M := by
      unfold commonMass testBound
      field_simp
    rw [he]
    linarith [mul_le_mul_of_nonneg_left ht.1 hα.le]
  have hu : M^4*t + (1-t) ≤ testBound M / 2 := by
    unfold testBound
    linarith [one_le_pow₀ (n:=4) U.one_le,
      mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ M^4)]
  constructor
  · refine le_trans (smul_le_smul_of_nonneg_right hl zero_le_one) ?_
    rw [add_smul]
    exact add_le_add hb.1 le_rfl
  · refine le_trans ?_ (smul_le_smul_of_nonneg_right hu zero_le_one)
    rw [add_smul]
    exact add_le_add hb.2 le_rfl

theorem residual_test (hA : LeftTest H β M a A) {s : ℕ} (hs : a+s = p)
    (hsmall : transferError M * (1/2)^s ≤ commonMass M) :
    LeftTest R β M (p+s) (U.residual A s) := by
  have hp := U.remaining_pos
  have hu := U.adjusted_interval hA hs hsmall
  have hn := smul_nonneg (inv_pos.mpr hp).le (sub_nonneg.mpr hu.1)
  refine ⟨((U.adjusted_before hA (by omega) s).sub (Avoid.one.real _)).real _, hn, ?_, ?_⟩
  · refine norm_of_upper hn (testBound_pos U.one_le).le ?_
    have h₁ := sub_le_self (U.adjusted A s) (smul_nonneg (commonMass_pos U.one_le).le
      (show (0 : Obs d n) ≤ 1 from zero_le_one))
    refine le_trans (smul_le_smul_of_nonneg_left (h₁.trans hu.2) (inv_pos.mpr hp).le) ?_
    rw [smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ zero_le_one
    rw [inv_mul_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right (commonMass_small U.one_le) (testBound_pos U.one_le).le,
      testBound_pos U.one_le]
  · rw [residual, gibbs_real_smul, gibbs_sub, U.adjusted_mean hA,
      gibbs_real_one U.cut.right, Complex.ofReal_inv, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), Complex.ofReal_one]

theorem increment_test (hA : LeftTest H β M a A) (ha : a ≤ p) (r : ℕ) :
    LeftTest R β M (p+(r+1)) (U.increment A r) := by
  let D := U.adjusted A (r+1) - U.adjusted A r
  have hD : Dᴴ = D := by unfold D; rw [conjTranspose_sub, U.adjusted_herm hA, U.adjusted_herm hA]
  have hnorm : ‖D‖ ≤ cost M r := by
    have h := norm_sub_le_of_le (U.adjusted_error hA (r+1)) (U.adjusted_error hA r)
    rw [sub_sub_sub_cancel_right, pow_succ] at h
    unfold cost
    have hx := mul_nonneg U.error_pos.le (by positivity : 0 ≤ (1/2:ℝ)^r)
    change ‖U.adjusted A (r+1) - U.adjusted A r‖ ≤ _
    linarith
  have hc := U.cost_pos r
  have hd : ‖(cost M r)⁻¹ • D‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc).le, inv_mul_le_iff₀ hc, mul_one]
    exact hnorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((U.adjusted_before hA ha (r+1)).sub
      ((U.adjusted_before hA ha r).weaken (by omega))).real _).add Avoid.one
  · have hh : ((cost M r)⁻¹ • D)ᴴ = (cost M r)⁻¹ • D := by
      rw [conjTranspose_smul, hD, star_trivial]
    have he := lower_of_norm hh hd
    rw [one_smul] at he
    simpa only [increment, D, sub_neg_eq_add] using sub_nonneg.mpr he
  · refine (norm_add_le _ _).trans ((add_le_add hd (norm_one.le)).trans ?_)
    linarith [testBound_ge U.one_le]
  · rw [increment, gibbs_add, gibbs_real_smul, gibbs_sub, U.adjusted_mean hA,
      U.adjusted_mean hA, sub_self, mul_zero, zero_add, gibbs_one R β U.cut.right]

end LocalCut
end Kpz.ThermalState
