import Kpz.Profile.WaveUniformDiagonalSquare
import Kpz.Profile.WaveUniformCumulative
import Kpz.Profile.WaveUniformAngularTransport

/-!
# Splitting at a corner into one-dimensional quotients

Both orders of the lines give the same full product. Consequently
the quotient of the two first transports is also a quotient of the
two last transports, with the reversed order. The latter pair has
a common input basis, as required by the variance estimate.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {A B C D U V X Y : SquareMatrix n}

def completeFlag (n : ℕ) [NeZero n] : Partition n n := Partition.balanced (NeZero.pos _) le_rfl

lemma complete_label (j : Fin n) : (completeFlag n).label j = j := by
  apply Fin.ext
  change j.val*n/n = j.val
  rw [Nat.mul_div_cancel _ (NeZero.pos n)]

lemma complete_blocks (A : SquareMatrix n) :
    (completeFlag n).blocks A = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [blocks]
  simp [blocks,complete_label,he]

omit [NeZero n] in
private lemma quotient_diagonal (A B : SquareMatrix n) (ha : ∀ i, A i i ≠ 0) :
    (Matrix.diagonal (fun i => A i i))⁻¹ * Matrix.diagonal (fun i => B i i) =
    Matrix.diagonal (fun i => B i i / A i i) := by
  have he : Matrix.diagonal (fun i => (A i i)⁻¹) * Matrix.diagonal (fun i => A i i) = 1 := by
    rw [diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (ha i)
  rw [Matrix.inv_eq_left_inv he,diagonal_mul_diagonal]
  congr 1
  funext i
  exact (div_eq_inv_mul _ _).symm

omit [NeZero n] in
lemma log_rail (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hu : Uᴴ*U=1) (j : Fin n) :
    diagonalLog (QR.transport (A*B) U) j =
      diagonalLog (QR.transport A (B*U)) j + diagonalLog (QR.transport B U) j := by
  have hv := unit_det hu
  have ht := det_mul_ne hb hv
  rw [transport_mul ht]
  exact diagonalLog_mul (QR.transport_upper (det_mul_ne ha ht)) (QR.transport_det ha ht)
    (QR.transport_upper ht) (QR.transport_det hb hv) j

theorem quotient_split
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (he : A*B=C*D) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (hx : (completeFlag n).Normal (QR.orth (B*U)) (QR.orth (Aᴴ*V)) X)
    (hy : (completeFlag n).Normal (QR.orth (D*U)) (QR.orth (Cᴴ*V)) Y)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    ∃ Z : SquareMatrix n, C⁻¹*A = Y*Z*X⁻¹ ∧ Z.det ≠ 0 ∧
      stretchSq Z = ∑ j, (diagonalLog (QR.transport D U) j -
        diagonalLog (QR.transport B U) j)^2 := by
  let T := QR.transport A (B*U)
  let S := QR.transport C (D*U)
  have hb' := det_mul_ne hb (unit_det hu)
  have hd' := det_mul_ne hd (unit_det hu)
  have ht : ∀ i, T i i ≠ 0 :=
    upper_diag_ne (QR.transport_upper (det_mul_ne ha hb')) (QR.transport_det ha hb')
  have hs : ∀ i, S i i ≠ 0 :=
    upper_diag_ne (QR.transport_upper (det_mul_ne hc hd')) (QR.transport_det hc hd')
  have hq (i) : T i i / S i i ≠ 0 := div_ne_zero (ht i) (hs i)
  have hh : A*(B*U)=C*(D*U) := by simp only [← Matrix.mul_assoc,he]
  have hr := (completeFlag n).toGroups.rectangle (completeFlag n).ordered
    ha hb' hc hd' hh hv hx hy hX hY
  rw [complete_blocks,complete_blocks,quotient_diagonal _ _ hs] at hr
  refine ⟨Matrix.diagonal (fun i => T i i / S i i),hr,?_,?_⟩
  · rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  rw [diagonal_square _ hq]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (ht i)) (norm_ne_zero_iff.mpr (hs i))]
  have ht' := log_rail ha hb hu i
  rw [he,log_rail hc hd hu i] at ht'
  change diagonalLog T i - diagonalLog S i = _
  unfold T S
  linarith only [ht']

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
