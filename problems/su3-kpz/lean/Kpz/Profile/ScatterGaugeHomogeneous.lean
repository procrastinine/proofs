import Kpz.Profile.ScatterGaugeSuffix
import Kpz.Profile.ScatterPermutation

/-!
# Homogeneous Lax factors under a change of origin

The coefficient of the new spectral variable is a scalar multiple
of a unitary. Factoring it out exposes the Lax factor for the moved
label. Homogeneous coordinates include the point at infinity, where
one of the usual affine representations would divide by zero.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]

def pencil (a : RowLabel) (p : Plane d) (x y : ℂ) :=
  x • (1 : Matrix d d ℂ) + y • a.factor p.val 0

def diag (p : Plane d) (x y : ℂ) :=
  x • (1-p.val) + y • p.val

lemma diag_mul (p : Plane d) (x y z w : ℂ) :
    diag p x y * diag p z w = diag p (x*z) (y*w) := by
  have hh := p.property.isIdempotentElem.eq
  have hp : (1-p.val)*(1-p.val) = 1-p.val := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hh,sub_self,sub_zero]
  have hl : (1-p.val)*p.val = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hh,sub_self]
  have hr : p.val*(1-p.val) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hh,sub_self]
  simp only [diag,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    hp,hl,hr,hh,smul_zero,add_zero,zero_add,smul_smul]
  rw [mul_comm z,mul_comm w]

lemma factor_diag (a : RowLabel) (p : Plane d) (z : ℂ) :
    a.factor p.val z = diag p (z-a.upper) (z-a.lower) := by
  simp only [RowLabel.factor,diag,smul_sub,sub_smul]
  abel

lemma pencil_diag (a : RowLabel) (p : Plane d) (x y : ℂ) :
    pencil a p x y = diag p (x-y*a.upper) (x-y*a.lower) := by
  rw [pencil,factor_diag,diag,diag]
  simp only [sub_smul,smul_sub,zero_smul,smul_add,smul_smul,smul_zero]
  abel

lemma rotor_pencil (a : RowLabel) (s : ℝ) (p : Plane d) :
    second a s • (rotor a s p).val = pencil a p 1 s := by
  rw [pencil_diag]
  change second a s • (1-p.val+phase a s • p.val) = diag p (second a s) (first a s)
  rw [smul_add,smul_smul,phase,mul_div_cancel₀ _ (second_ne a s),diag]

lemma moved_pencil (a : RowLabel) (s : ℝ) (p : Plane d) (z : ℂ) :
    pencil a p 1 s * (moved a s).factor p.val z = pencil a p z (1+s*z) := by
  rw [pencil_diag,factor_diag,diag_mul,pencil_diag,moved_first,moved_second]
  have e (w : ℂ) (h : 1-s*w ≠ 0) :
      (1-s*w)*(z-w/(1-s*w)) = z-(1+s*z)*w := by
    rw [mul_sub,mul_div_cancel₀ _ h]
    ring
  exact congrArg₂ (diag p) (e a.upper (second_ne _ _)) (e a.lower (first_ne _ _))

lemma twist_factor (a : RowLabel) (p : Plane d) (u : unitaryGroup d ℂ) (z : ℂ) :
    u.val * a.factor (rotatePlane u⁻¹ p).val z = a.factor p.val z * u.val := by
  have hu : u.val * u.valᴴ = 1 := mul_eq_one_comm.mp (UnitaryGroup.star_mul_self u)
  have he : u.val * (rotatePlane u⁻¹ p).val = p.val * u.val := by
    change u.val * (u.valᴴ * p.val * u.valᴴᴴ) = _
    rw [conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  simp only [RowLabel.factor,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,he]

def batch (a : ι → RowLabel) (L : List ι) (p : ι → Plane d) (x y : ℂ) :=
  (L.map fun i => pencil (a i) (p i) x y).prod

lemma batch_cons (a : ι → RowLabel) (i : ι) (L : List ι) (p : ι → Plane d) (x y : ℂ) :
    batch a (i::L) p x y = pencil (a i) (p i) x y * batch a L p x y := rfl

lemma batch_zero (a : ι → RowLabel) (L : List ι) (p : ι → Plane d) (x : ℂ) :
    batch a L p x 0 = x^L.length • (1 : Matrix d d ℂ) := by
  induction L with
  | nil => simp [batch]
  | cons i L ih =>
    rw [batch_cons,ih,pencil,zero_smul,add_zero,Matrix.smul_mul,Matrix.one_mul,smul_smul,
      List.length_cons,pow_succ']

lemma batch_scale (a : ι → RowLabel) (L : List ι) (p : ι → Plane d) (x : ℂ)
    {y : ℂ} (hy : y ≠ 0) : batch a L p x y = y^L.length • product a L p (x/y) := by
  induction L with
  | nil => simp [batch]
  | cons i L ih =>
    have he : pencil (a i) (p i) x y = y • (a i).factor (p i).val (x/y) := by
      rw [RowLabel.factor_linear,smul_add,smul_smul,mul_div_cancel₀ _ hy]
      rfl
    rw [batch_cons,ih,he,product_cons,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      List.length_cons,pow_succ']

lemma batch_reorder {a : ι → RowLabel} {L M : List ι} {T : (ι → Plane d) → ι → Plane d}
    (h : Reorders a L M T) (p : ι → Plane d) (x y : ℂ) :
    batch a M (T p) x y = batch a L p x y := by
  by_cases hy : y = 0
  · rw [hy,batch_zero,batch_zero,h.perm.length_eq]
  rw [batch_scale _ _ _ _ hy,batch_scale _ _ _ _ hy,h.perm.length_eq,h.factors]

end Kpz.Profile.Gauge
