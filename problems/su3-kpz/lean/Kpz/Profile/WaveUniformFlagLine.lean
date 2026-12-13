import Kpz.Profile.WaveUniformSite
import Kpz.Profile.WaveUniformTransfer

/-!
# A transported flag observed at one rank

In a unitary frame the line at rank `j` is the difference of two
orthogonal projections. An upper triangular transition transports
both of their ranges, and the inverse transition transports the
annihilators in the reverse direction.
-/

noncomputable section

open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ} {T A U W : SquareMatrix n}

def columns (U : SquareMatrix n) (hk : k ≤ n) := U.submatrix id (Fin.castLE hk)

lemma columns_eq (U : SquareMatrix n) (hk : k ≤ n) : columns U hk = U * frame hk := by
  rw [frame,← Matrix.submatrix_id_id U,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  simp [columns]

lemma columns_iso (hu : Uᴴ * U = 1) (hk : k ≤ n) :
    (columns U hk)ᴴ * columns U hk = 1 := by
  rw [columns_eq]
  exact product_isometry hu (frame_iso _)

lemma upper_prefix (ht : T.BlockTriangular id) (hk : k ≤ n) :
    T*frame hk = frame hk * principal hk T := by
  rw [← columns_eq]
  ext i j : 1
  rw [Matrix.mul_apply]
  by_cases h : i.val < k
  · let r : Fin k := ⟨i.val,h⟩
    rw [Finset.sum_eq_single r]
    · change T i (Fin.castLE hk j) = (1:SquareMatrix n) i i * T i (Fin.castLE hk j)
      rw [Matrix.one_apply_eq,one_mul]
    · intro s _ hs
      have hx : i ≠ Fin.castLE hk s := fun he =>
        hs (Fin.ext (congrArg (Fin.val (n:=n)) he.symm))
      exact (mul_eq_zero_of_left (Matrix.one_apply_ne hx) _)
    simp
  rw [Finset.sum_eq_zero]
  · exact ht (show id (Fin.castLE hk j) < id i from j.isLt.trans_le (le_of_not_gt h))
  intro s _
  have hx : i ≠ Fin.castLE hk s := fun he => h (by rw [he]; exact s.isLt)
  exact (mul_eq_zero_of_left (Matrix.one_apply_ne hx) _)

lemma move_columns (hw : Wᴴ * W = 1) (ht : (Wᴴ*A*U).BlockTriangular id) (hk : k ≤ n) :
    A*columns U hk = columns W hk * principal hk (Wᴴ*A*U) := by
  rw [columns_eq,columns_eq,Matrix.mul_assoc W,← upper_prefix ht,
    ← Matrix.mul_assoc W,← Matrix.mul_assoc W,← Matrix.mul_assoc W,
    mul_eq_one_comm.mp hw,Matrix.one_mul,Matrix.mul_assoc]

def screen (U : SquareMatrix n) (hk : k ≤ n) := columns U hk * (columns U hk)ᴴ

theorem projection {m : ℕ} {V : Matrix (Fin n) (Fin m) ℂ} (hv : Vᴴ*V=1) :
    IsStarProjection (V*Vᴴ) := by
  constructor
  · show (V*Vᴴ)*(V*Vᴴ) = _
    rw [← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  · change (V*Vᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose]

lemma screen_star (hu : Uᴴ*U=1) (hk : k ≤ n) : IsStarProjection (screen U hk) :=
  projection (columns_iso hu hk)

lemma screen_move (hw : Wᴴ * W = 1) (ht : (Wᴴ*A*U).BlockTriangular id) (hk : k ≤ n) :
    screen W hk * (A * screen U hk) = A * screen U hk := by
  rw [screen,screen,← Matrix.mul_assoc A,move_columns hw ht hk]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (columns W hk)ᴴ,columns_iso hw,Matrix.one_mul]

lemma screen_complement (hu : Uᴴ*U=1) (hw : Wᴴ*W=1)
    (ht : (Wᴴ*A*U).BlockTriangular id) (hk : k ≤ n) :
    (1-screen W hk) * (A⁻¹ᴴ * (1-screen U hk)) = A⁻¹ᴴ * (1-screen U hk) := by
  have hs : (Uᴴ*A⁻¹*W).BlockTriangular id := by
    have hg := upper_inverse ht
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hu,
      Matrix.inv_eq_right_inv hw,← Matrix.mul_assoc] at hg
    exact hg
  have hh := congrArg Matrix.conjTranspose (screen_move hu hs hk)
  have h₁ : (screen U hk)ᴴ = screen U hk := (screen_star hu hk).isSelfAdjoint
  have h₂ : (screen W hk)ᴴ = screen W hk := (screen_star hw hk).isSelfAdjoint
  simp only [conjTranspose_mul,h₁,h₂] at hh
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_self,← Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.mul_one,hh,sub_self]

def axis (U : SquareMatrix n) (j : Fin n) : Ray n := Matrix.replicateCol _ (U.col j)

def slit (U : SquareMatrix n) (j : Fin n) := axis U j * (axis U j)ᴴ

lemma axis_unit (hu : Uᴴ*U=1) (j : Fin n) : (axis U j)ᴴ * axis U j = 1 := by
  ext a b : 1
  rw [Subsingleton.elim b a,one_apply_eq]
  exact congrArg (fun Y : SquareMatrix n => Y j j) hu |>.trans (one_apply_eq _)

lemma slit_star (hu : Uᴴ*U=1) (j : Fin n) : IsStarProjection (slit U j) :=
  projection (axis_unit hu j)

lemma slit_trace (hu : Uᴴ*U=1) (j : Fin n) : trace (slit U j) = 1 := by
  rw [slit,trace_mul_comm,axis_unit hu]
  simp

lemma screen_step (U : SquareMatrix n) (j : Fin n) :
    screen U j.isLt = screen U j.isLt.le + slit U j := by
  ext a b : 1
  rw [screen,Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.add_apply,screen,Matrix.mul_apply,
    slit,Matrix.mul_apply,Fin.sum_univ_one]
  rfl

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
