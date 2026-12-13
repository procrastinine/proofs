module

public import Kpz.Profile.WaveUniformSelection
public import Kpz.Profile.WaveUniformQuotient
public import Kpz.Profile.WaveUniformFrameDrift

/-!
# Drift and fluctuations of an interval quotient

We remove a scalar drift from each interval. A column of the
centred matrix is the residual of an upper triangular transport,
while a column of its inverse adjoint is the residual in reverse
order. These are precisely the two estimates needed for a direct
segment.
-/

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

open RankOne

variable {n m k : ℕ} {A B G U V : SquareMatrix n} {P : Groups n m} {j : Fin n}

namespace Groups.Selection

variable (J : P.Selection j k)

lemma compose (U A : SquareMatrix n) : U * J.frame A = J.frame (U*A) := by
  rw [frame,frame,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]

lemma orthogonal (ha : A.BlockTriangular P.label) (hu : Uᴴ * U = 1) (l : Fin k) :
    ∑ i, star (J.frame (U*A) i l.castSucc) * ((U * P.blocks A).col j) i = 0 := by
  change (((U*A)ᴴ * (U * P.blocks A)) (J.idx l.castSucc) j) = 0
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [conjTranspose_apply]
  by_cases hi : P.label i = P.label j
  · rw [ha ((J.earlier l).trans_eq hi.symm),star_zero,zero_mul]
  rw [blocks,of_apply,ite_eq_right hi,mul_zero]

lemma residual (ha : A.BlockTriangular P.label) (hd : A.det ≠ 0)
    (hu : Uᴴ * U = 1) (he : G * V = U * A) :
    Residual (G * J.frame V) ((U * P.blocks A).col j) := by
  rw [J.compose,he]
  refine ⟨?_,J.orthogonal ha hu⟩
  obtain ⟨c,hc,he⟩ := J.coordinates ha hd
  refine ⟨c,hc,?_⟩
  rw [← J.compose,← Matrix.mulVec_mulVec,he]
  rfl

lemma projected (ha : A.BlockTriangular P.label) (hd : A.det ≠ 0)
    (hu : Uᴴ * U = 1) (he : G * V = U * A) (z : ℝ)
    (hb : ∀ i, B i j = (exp z : ℂ) * P.blocks A i j) :
    ∃ (y : Fin n → ℂ) (R : SquareMatrix n), Residual (G * J.frame V) y ∧ Rᴴ * R = 1 ∧
      ∀ i, B i j = (exp z : ℂ) * (R *ᵥ y) i := by
  refine ⟨_,Uᴴ,J.residual ha hd hu he,?_,?_⟩
  · rw [conjTranspose_conjTranspose,mul_eq_one_comm.mpr hu]
  intro i
  rw [hb]
  change _ * _ = _ * ((Uᴴ * (U * P.blocks A)) i j)
  rw [← Matrix.mul_assoc,hu,Matrix.one_mul]

end Groups.Selection

namespace Partition

variable (P : Partition n m)

def rate (b : Fin m) : ℝ := n-2*(P.lo b:ℝ)-1

def shift (t : ℝ) : SquareMatrix n :=
  diagonal ((fun b => (exp (P.rate b * t) : ℂ)) ∘ P.label)

lemma shift_add (s t : ℝ) : P.shift (s+t) = P.shift s * P.shift t := by
  rw [shift,shift,shift,diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [Function.comp_apply,mul_add,Real.exp_add,Complex.ofReal_mul]

lemma shift_zero : P.shift 0 = 1 := by
  rw [shift,← Matrix.diagonal_one]
  congr 1
  funext i
  simp

lemma shift_inverse (t : ℝ) : (P.shift t)⁻¹ = P.shift (-t) := by
  apply Matrix.inv_eq_left_inv
  rw [← P.shift_add,neg_add_cancel,P.shift_zero]

lemma shift_adjoint (t : ℝ) : (P.shift t)ᴴ = P.shift t := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [conjTranspose_apply,shift,diagonal_apply_eq,Function.comp_apply,Complex.star_def,Complex.conj_ofReal]
  simp [shift,h,Ne.symm h]

lemma shift_commute (A : SquareMatrix n) (t : ℝ) :
    P.shift t * P.blocks A = P.blocks A * P.shift t :=
  P.toGroups.blocks_commute _ _

lemma rate_bound (b : Fin m) : |P.rate b| ≤ n := by
  have h := (P.inside (P.peak b)).1
  rw [P.section_eq] at h
  have hr : (P.lo b:ℝ) + 1 ≤ n := by exact_mod_cast (lt_of_le_of_lt h (P.peak b).isLt)
  rw [rate,abs_le]
  constructor <;> linarith [show 0 ≤ (P.lo b:ℝ) from Nat.cast_nonneg _]

lemma shift_drift (hn : 0 < n) (t : ℝ) : Drift (P.shift t) (n*t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let c : Fin n → ℝ := fun i => P.rate (P.label i) / n
  have he : P.shift t = diagonal (fun i => (exp (c i * (n*t)):ℂ)) := by
    rw [shift]
    congr 1
    funext i
    simp only [Function.comp_apply,c,← mul_assoc,div_mul_cancel₀ _ hn'.ne']
  rw [he]
  refine Drift.diagonal _ _ fun i => ?_
  rw [show c i = _ / (n:ℝ) from rfl,abs_div,abs_of_pos hn',div_le_iff₀ hn',one_mul]
  exact P.rate_bound _

def centred (A : SquareMatrix n) (t : ℝ) := P.blocks A * P.shift (-t)

lemma centred_column (A : SquareMatrix n) (t : ℝ) (i j : Fin n) :
    P.centred A t i j = (exp (-P.rate (P.label j)*t):ℂ) * P.blocks A i j := by
  rw [centred,shift,mul_diagonal,Function.comp_apply,mul_neg,neg_mul,mul_comm]

lemma centred_dual (ha : A.BlockTriangular P.label) (hd : A.det ≠ 0) (t : ℝ) :
    (P.centred A t)⁻¹ᴴ = P.blocks A⁻¹ᴴ * P.shift t := by
  rw [centred,Matrix.mul_inv_rev,conjTranspose_mul,P.shift_inverse,neg_neg,P.shift_adjoint,
    P.toGroups.blocks_adjoint,P.toGroups.blocks_inverse ha hd]

lemma dual_column (ha : A.BlockTriangular P.label) (hd : A.det ≠ 0) (t : ℝ) (i j : Fin n) :
    (P.centred A t)⁻¹ᴴ i j =
      (exp (-(-P.rate (P.label j))*t):ℂ) * P.toGroups.reverse.blocks A⁻¹ᴴ i j := by
  rw [P.centred_dual ha hd,shift,mul_diagonal,Function.comp_apply,neg_neg,
    P.toGroups.reverse_blocks,mul_comm]

end Partition

end Kpz.Profile.UniformColour.Certificate.Angular
