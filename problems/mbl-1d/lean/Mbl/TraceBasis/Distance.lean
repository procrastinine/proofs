module

public import Mbl.TraceBasis.Field

/-!
# The trace distance on unitary matrix fields

The distance is the square root of the average Hilbert–Schmidt
square. A weighted inequality on scalar entries proves the triangle
inequality even if the fields agree only almost everywhere.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

lemma complex_triangle (x y : ℂ) (a b : ℝ) :
    a * b * Complex.normSq (x + y) ≤
      b * (a + b) * Complex.normSq x + a * (a + b) * Complex.normSq y := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
    Complex.add_re, Complex.add_im]
  linarith only [sq_nonneg (b * x.re - a * y.re), sq_nonneg (b * x.im - a * y.im)]

lemma hs_triangle {K : Type*} [Fintype K] (X Y : Matrix K K ℂ) (a b : ℝ) :
    a * b * hsSq (X + Y) ≤ b * (a + b) * hsSq X + a * (a + b) * hsSq Y := by
  simp only [hsSq_eq_sum, ← mul_div_assoc, ← add_div, Matrix.add_apply, Finset.mul_sum,
    ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => complex_triangle _ _ _ _) (by positivity)

lemma sqrt_triangle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b * z ≤ b * (a + b) * x + a * (a + b) * y) :
    Real.sqrt z ≤ Real.sqrt x + Real.sqrt y := by
  by_contra! he
  let δ := (Real.sqrt z - (Real.sqrt x + Real.sqrt y)) / 3
  let a := Real.sqrt x + δ
  let b := Real.sqrt y + δ
  have hp : 0 < δ := by unfold δ; linarith
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : x ≤ a ^ 2 := by
    calc
      _ = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
      _ ≤ _ := (sq_le_sq₀ (Real.sqrt_nonneg _) ha.le).mpr (le_add_of_nonneg_right hp.le)
  have hb' : y ≤ b ^ 2 := by
    calc
      _ = Real.sqrt y ^ 2 := (Real.sq_sqrt hy).symm
      _ ≤ _ := (sq_le_sq₀ (Real.sqrt_nonneg _) hb.le).mpr (le_add_of_nonneg_right hp.le)
  have hz : z ≤ (a + b) ^ 2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    calc
      _ ≤ _ := h a b ha.le hb.le
      _ ≤ b * (a + b) * a^2 + a * (a + b) * b^2 :=
        add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity))
          (mul_le_mul_of_nonneg_left hb' (by positivity))
      _ = _ := by ring
  have h' := (Real.sqrt_le_iff.mpr ⟨by positivity, hz⟩ : Real.sqrt z ≤ a + b)
  unfold a b δ at h'
  linarith

namespace Field

variable {S : Layer}

lemma square_comm (U V : Field S) : square U V = square V U := by
  have he (x : S.Ω) : hsSq (U.matrix x - V.matrix x) = hsSq (V.matrix x - U.matrix x) := by
    rw [← neg_sub, hsSq, hsSq, star_neg, neg_mul_neg]
  simp only [square, he]

lemma square_self (U : Field S) : square U U = 0 := by simp [square, hsSq]

lemma square_triangle (U V W : Field S) :
    Real.sqrt (square U W) ≤ Real.sqrt (square U V) + Real.sqrt (square V W) := by
  apply sqrt_triangle (square_nonneg U V) (square_nonneg V W)
  intro a b _ _
  have hi (X Y : Field S) := integrable_distance (μ := S.μ)
    X.measurable X.unitary Y.measurable Y.unitary
  unfold square
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi U V).const_mul _) ((hi V W).const_mul _)]
  refine integral_mono ((hi U W).const_mul _) (((hi U V).const_mul _).add
    ((hi V W).const_mul _)) (fun x => ?_)
  simpa only [sub_add_sub_cancel] using
    hs_triangle (U.matrix x - V.matrix x) (V.matrix x - W.matrix x) a b

/-- The square root of the optimal error is 1-Lipschitz.
This sharper form gives the quantitative converse on the completion. -/
theorem error_triangle (U V : Field S) :
    Real.sqrt U.error ≤ Real.sqrt V.error + Real.sqrt (U.square V) := by
  apply sqrt_triangle V.error_nonneg (U.square_nonneg V)
  intro a b ha hb
  have hi (X : Field S) := integrable_basisError (μ := S.μ)
    S.valid S.measurable X.measurable X.unitary
  have hd := integrable_distance (μ := S.μ) U.measurable U.unitary V.measurable V.unitary
  unfold error square
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi V).const_mul _) (hd.const_mul _)]
  exact integral_mono ((hi U).const_mul _) (((hi V).const_mul _).add (hd.const_mul _))
    (fun x => (S.valid x).weighted_change (U.unitary x) (V.unitary x) ha hb)

end Field

end Mbl.TraceBasis
