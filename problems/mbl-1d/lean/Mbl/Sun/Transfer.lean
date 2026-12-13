module

public import Mbl.Sun.Resolvent
public import Mbl.Memory.Spectrum

/-!
# Redistribution of spectral weight

The scalar integral controls the fraction of an initial vector that
moves a distance comparable to the resolution w. Both the initial and
the final eigenvalue can vary with the field. The formula is pointwise
in each eigenbasis, including repeated eigenvalues, and the sum is
continuous even across crossings.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Interval Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A smooth cost for a displacement x at resolution w. -/
def cost (w x : ℝ) : ℝ := x ^ 2 / (w ^ 2 + x ^ 2)

/-- Resolvent form of the transfer cost for the vector u. -/
def loss (A B : Matrix ι ι ℂ) (w : ℝ) (u : ι → ℂ) (x : ℝ) : ℝ :=
  (response A B w (A *ᵥ u) x).im / w

variable {A B U : Matrix ι ι ℂ} {u : ι → ℂ} {w : ℝ}

theorem loss_nonneg (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (u : ι → ℂ) (x : ℝ) : 0 ≤ loss A B w u x :=
  div_nonneg (response_im_nonneg hA hB hw (by simp) _) hw.le

theorem loss_continuous (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (u : ι → ℂ) : Continuous (loss A B w u) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc := (response_differentiableAt (z := x) hA hB hw
    (by simp) (A *ᵥ u)).continuousAt
  exact (Complex.continuous_im.continuousAt.comp
    (hc.comp Complex.continuous_ofReal.continuousAt)).div_const w

/-- The initial slope is extremal. The perturbation can lead to any
other slope separated from it by the fixed amount d. -/
theorem loss_average (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) {d : ℝ} (hd : 0 < d) (hv : B *ᵥ A *ᵥ u = (d : ℂ) • (A *ᵥ u))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ in a..b, loss A B w u x) ≤
      Real.pi / (d * w) * (star (A *ᵥ u) ⬝ᵥ A *ᵥ u).re := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := resolvent_average hA hB hw ((d : ℂ)⁻¹ • (A *ᵥ u)) hab
  rw [mulVec_smul, hv, inv_smul_smul₀ hd', star_smul, smul_dotProduct,
    smul_eq_mul, star_inv₀, Complex.star_def, conj_ofReal, ← ofReal_inv,
    re_ofReal_mul] at h
  unfold loss
  rw [intervalIntegral.integral_div]
  exact (div_le_div_of_nonneg_right h hw.le).trans (by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    exact le_of_eq (by ring))

private lemma rotate_dot (hU : U ∈ unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) :
    star x ⬝ᵥ y = star (star U *ᵥ x) ⬝ᵥ (star U *ᵥ y) := by
  rw [star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec,
    mulVec_mulVec, (Unitary.mem_iff.mp hU).2, one_mulVec]

private lemma rotate_mul (hU : U ∈ unitary (Matrix ι ι ℂ))
    {E : ι → ℝ} (hE : coords U A = realDiag E) (y : ι → ℂ) (j : ι) :
    (star U *ᵥ A *ᵥ y) j = (E j : ℂ) * (star U *ᵥ y) j := by
  rw [← mulVec_diagonal (fun k => (E k : ℂ)), ← realDiag, ← hE, coords,
    ← mulVec_mulVec, mulVec_mulVec y U, (Unitary.mem_iff.mp hU).2,
    one_mulVec, mulVec_mulVec]

private lemma scalar_loss (hw : 0 < w) (e : ℝ) (a b y : ℂ)
    (ha : a = (e : ℂ) * b) (hy : ((e : ℂ) - w * I) * y = a) :
    (star a * y).im / w = cost w e * normSq b := by
  have hn : (e : ℂ) - w * I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, zero_im] at hi
    linarith
  have h' : y = a / ((e : ℂ) - w * I) :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans hy)
  rw [h', ← mul_div_assoc, mul_comm (star a), Complex.star_def, mul_conj,
    ha, Complex.normSq_mul, normSq_ofReal, div_im]
  simp only [ofReal_im, ofReal_re, sub_im, sub_re, mul_im, mul_re, I_im, I_re,
    zero_mul, mul_zero, mul_one, zero_div, sub_zero, zero_sub, cost,
    normSq_apply]
  field_simp
  ring

/-- Calculating the smoothed cost in any eigenbasis gives the same
continuous function of the field. -/
theorem loss_spectral (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hu : B *ᵥ u = 0) (x : ℝ)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) {E : ι → ℝ}
    (hE : coords U (A - (x : ℂ) • B) = realDiag E) :
    loss A B w u x =
      ∑ j, cost w (E j) * normSq ((star U *ᵥ u) j) := by
  let y := (pencil A B w x)⁻¹ *ᵥ A *ᵥ u
  have hs : pencil A B w x *ᵥ y = A *ᵥ u :=
    pencil_solve hA hB hw (by simp) _
  change (star (A *ᵥ u) ⬝ᵥ y).im / w = _
  rw [rotate_dot hU, dotProduct, Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply]
  apply scalar_loss hw
  · simpa only [sub_mulVec, smul_mulVec, hu, smul_zero, sub_zero]
      using rotate_mul hU hE u j
  · have h := congrArg (fun v => (star U *ᵥ v) j) hs
    rw [pencil, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, Pi.sub_apply,
      rotate_mul hU hE, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← sub_mul] at h
    exact h

end Mbl.Sun
