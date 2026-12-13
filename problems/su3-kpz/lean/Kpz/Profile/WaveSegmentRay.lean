import Kpz.Profile.WaveSegmentRotated
import Kpz.Profile.WaveSegmentAxis

/-!
# The length of a transported test direction
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open _root_.Kpz.Profile.UniformColour.Certificate.Angular _root_.Kpz.Profile.UniformColour.Certificate.Angular.RankOne

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}

open Angular.RankOne.Rail

lemma reduce_norm (B : Operator n) (hb : B * plane W = B) :
    ‖B‖ = ‖B * W‖ := by
  have he : (B * W)ᴴᴴ * (B * W)ᴴ = Bᴴᴴ * Bᴴ := by
    rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose,conjTranspose_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc B W,show W * Wᴴ = plane W from rfl,hb]
  have hh := congrArg norm he
  rw [l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose,l2_opNorm_conjTranspose] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rwa [sq,sq,eq_comm])

lemma forward_norm (B : Operator n) (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r)
    (he : plane W = layer U hl hr) :
    ‖forward B U hl hr‖ = ‖forward B U hl hr * W‖ := by
  apply reduce_norm
  rw [he,forward,Matrix.mul_assoc _ (layer U hl hr),layer_square U _ _ h]

lemma line_formula (U V : Group n) (A : Operator n) (j : Fin n) :
    slit U.val j *ᵥ A *ᵥ V.val.col j =
      ((U.valᴴ * A * V.val) j j) • U.val.col j := by
  rw [slit,← mulVec_mulVec,Matrix.mul_assoc]
  ext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

def intensity (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (c : ℝ)
    (A : Operator n) (x : Fin n → ℂ) :=
  exp (-2*c) * ∑ i, ‖(forward A U hl hr *ᵥ x) i‖^2

lemma growth_eq (U : Group n) (ha : A.det ≠ 0) (j : Fin n) :
    ‖((advance A U).valᴴ * A * U.val) j j‖ = exp (growth U j A) :=
  (exp_log (norm_pos_iff.mpr (diagonal_ne U j ha))).symm

lemma intensity_eq (ha : A.det ≠ 0) (j : Fin n) (hr : r ≤ n) (c : ℝ)
    (hp : screen U.val j.isLt.le = screen V.val j.isLt.le)
    (hx : layer U j.isLt.le hr *ᵥ V.val.col j = V.val.col j) :
    intensity U j.isLt.le hr c A (V.val.col j) = exp (-2*c) * exp (2*growth V j A) := by
  rw [intensity,layer_col ha j hr hp hx,line_formula]
  simp only [Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum,column_law _ (unit _),mul_one]
  rw [growth_eq _ ha,two_mul (growth V j A),exp_add,pow_two]

lemma intensity_pow (ha : A.det ≠ 0) (j : Fin n) (hr : r ≤ n) (c : ℝ) (q : ℕ)
    (hp : screen U.val j.isLt.le = screen V.val j.isLt.le)
    (hx : layer U j.isLt.le hr *ᵥ V.val.col j = V.val.col j) :
    intensity U j.isLt.le hr c A (V.val.col j)^q =
      exp (-2*q*c) * exp (2*q*growth V j A) := by
  rw [intensity_eq ha j hr c hp hx,mul_pow,← exp_nat_mul,← exp_nat_mul]
  congr 2 <;> ring

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
