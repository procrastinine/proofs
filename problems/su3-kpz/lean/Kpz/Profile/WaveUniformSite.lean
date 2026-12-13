module

public import Kpz.Profile.WaveUniformRankOne
public import Kpz.Profile.WaveUniformVolume
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant-one rank-one factor

One complex line gives a matrix exponential whose determinant is
one. On every orthonormal frame the squared volume changes by a
scalar and an affine function of the mass projected onto that
frame. The volume ratio at consecutive ranks is therefore exactly
the update used for the column moments.
-/

@[expose] public section

noncomputable section

open Matrix Real
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ}

abbrev Ray (n : ℕ) := Matrix (Fin n) (Fin 1) ℂ

def site (v : Ray n) (z : ℂ) : SquareMatrix n :=
  Complex.exp (-z/n) • (1 + (Complex.exp z - 1) • (v * vᴴ))

def mass (v : Ray n) (U : Matrix (Fin n) (Fin k) ℂ) :=
  ∑ i, ‖(Uᴴ * v) i 0‖^2

def sqVolume (G : SquareMatrix n) (U : Matrix (Fin n) (Fin k) ℂ) :=
  ((G*U)ᴴ * (G*U)).det.re

variable {v : Ray n} {U : Matrix (Fin n) (Fin k) ℂ}

lemma site_zero (v : Ray n) : site v 0 = 1 := by simp [site]

lemma site_add (hv : vᴴ * v = 1) (z w : ℂ) : site v z * site v w = site v (z+w) := by
  have hp : v * vᴴ * (v * vᴴ) = v * vᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc v vᴴ v,hv,Matrix.mul_one]
  rw [site,site,site,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.exp_add,neg_add,add_div]
  congr 1
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,hp,smul_smul,
    ← add_assoc,add_assoc (1 : SquareMatrix n),add_assoc (1 : SquareMatrix n),← add_smul,← add_smul]
  rw [show Complex.exp w - 1 + (Complex.exp z - 1) + (Complex.exp z - 1) * (Complex.exp w - 1)
    = Complex.exp (z+w)-1 by rw [Complex.exp_add]; ring]

lemma site_adjoint (v : Ray n) (z : ℂ) : (site v z)ᴴ = site v (conj z) := by
  simp only [site,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_one,Complex.star_def,← Complex.exp_conj,
    map_sub,map_div₀,map_neg,map_natCast,map_one]

theorem site_det (hn : 0 < n) (hv : vᴴ * v = 1) (z : ℂ) : (site v z).det = 1 := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [site,det_smul,Fintype.card_fin,← Complex.exp_nat_mul,mul_div_cancel₀ _ hn',
    ← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul,hv,det_fin_one,Matrix.add_apply,
    Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,add_sub_cancel,← Complex.exp_add,
    neg_add_cancel,Complex.exp_zero]

lemma site_unitary (hv : vᴴ * v = 1) (z : ℂ) (hz : z.re = 0) :
    (site v z)ᴴ * site v z = 1 := by
  rw [site_adjoint,site_add hv,add_comm,Complex.add_conj,hz,mul_zero,Complex.ofReal_zero,site_zero]

lemma mass_gram (v : Ray n) (U : Matrix (Fin n) (Fin k) ℂ) :
    ((Uᴴ * v)ᴴ * (Uᴴ * v)) 0 0 = (mass v U : ℂ) := by
  rw [mass,Complex.ofReal_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma mass_nonneg (v : Ray n) (U : Matrix (Fin n) (Fin k) ℂ) :
    0 ≤ mass v U := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem site_volume (hv : vᴴ * v = 1) (hu : Uᴴ * U = 1) (z : ℂ) :
    sqVolume (site v z) U = exp (-(2/n)*z.re)^k * (1 + tilt z.re * mass v U) := by
  have he : (site v z * U)ᴴ * (site v z * U) =
      (exp (-(2/n)*z.re):ℂ) • (1+(tilt z.re:ℂ) • ((Uᴴ * v) * (Uᴴ * v)ᴴ)) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,site_adjoint,
      site_add hv,add_comm,Complex.add_conj,site,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,hu,Matrix.mul_smul,Matrix.smul_mul,tilt]
    rw [Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_one,
      conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2
    push_cast
    ring
  rw [sqVolume,he,det_smul,Fintype.card_fin,← Matrix.smul_mul,det_one_add_mul_comm,
    Matrix.mul_smul,det_fin_one,Matrix.add_apply,one_apply_eq,Matrix.smul_apply,mass_gram,
    smul_eq_mul,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_re]

lemma mass_le (hv : vᴴ * v = 1) (hu : Uᴴ * U = 1) : mass v U ≤ 1 := by
  let Z := Uᴴ * v
  have he : (v-U*Z)ᴴ * (v-U*Z) = 1 - Zᴴ * Z := by
    have he : vᴴ * U = Zᴴ := by simp [Z]
    have hu' : Zᴴ*Uᴴ*(U*Z) = Zᴴ*Z := by
      rw [← Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Uᴴ U,hu,Matrix.mul_one]
    rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      hv,← Matrix.mul_assoc vᴴ U Z,he,hu',Matrix.mul_assoc Zᴴ Uᴴ v,show Uᴴ * v = Z from rfl,
      sub_self,sub_zero]
  have hn : 0 ≤ (((v-U*Z)ᴴ * (v-U*Z)) 0 0).re := by
    rw [Matrix.mul_apply,Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  rw [he,Matrix.sub_apply,one_apply_eq,← show (Uᴴ * v) = Z from rfl,mass_gram,
    Complex.sub_re,Complex.one_re,Complex.ofReal_re] at hn
  exact sub_nonneg.mp hn

def lowerFrame (V : Matrix (Fin n) (Fin (k+1)) ℂ) :=
  V.submatrix id Fin.castSucc

lemma lowerFrame_iso {V : Matrix (Fin n) (Fin (k+1)) ℂ} (hV : Vᴴ * V = 1) :
    (lowerFrame V)ᴴ * lowerFrame V = 1 := by
  ext i j
  have he := congrArg (fun B => B i.castSucc j.castSucc) hV
  simpa only [lowerFrame,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq,
    Matrix.one_apply,Fin.castSucc_inj] using he

def coordinate (v : Ray n) (V : Matrix (Fin n) (Fin (k+1)) ℂ) :=
  ‖(Vᴴ * v) (Fin.last k) 0‖^2

lemma sum_coordinate (v : Ray n) (V : Matrix (Fin n) (Fin (k+1)) ℂ) :
    mass v V = coordinate v V + mass v (lowerFrame V) := by
  rw [mass,Fin.sum_univ_castSucc,add_comm,coordinate,mass]
  rfl

lemma coordinate_unit (hv : vᴴ * v = 1) {V : Matrix (Fin n) (Fin (k+1)) ℂ}
    (hV : Vᴴ * V = 1) : coordinate v V ∈ Set.Icc (0:ℝ) 1 := by
  have h := mass_le hv hV
  rw [sum_coordinate] at h
  exact ⟨sq_nonneg _, by linarith only [h,mass_nonneg v (lowerFrame V)]⟩

def quotient (A : SquareMatrix n) (V : Matrix (Fin n) (Fin (k+1)) ℂ) :=
  sqVolume A V / sqVolume A (lowerFrame V)

theorem site_quotient (hv : vᴴ * v = 1) {V : Matrix (Fin n) (Fin (k+1)) ℂ}
    (hV : Vᴴ * V = 1) (z : ℂ) :
    quotient (site v z) V = exp (-(2/n)*z.re) *
      ratio (tilt z.re) (coordinate v V) (mass v (lowerFrame V)) := by
  rw [quotient,site_volume hv hV,site_volume hv (lowerFrame_iso hV),sum_coordinate,pow_succ,
    mul_assoc, mul_div_mul_left _ _ (by positivity),mul_div_assoc,ratio]

lemma gram_mul {l : ℕ} (A : Matrix (Fin l) (Fin k) ℂ) (B : SquareMatrix k) :
    (((A*B)ᴴ * (A*B)).det).re = (Aᴴ * A).det.re * ‖B.det‖^2 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ Aᴴ A,det_mul,det_mul,
    det_conjTranspose,Complex.star_def,mul_comm _ (Aᴴ * A).det,mul_assoc,
    mul_comm (conj B.det),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma sqVolume_mul {G : SquareMatrix n} {V : Matrix (Fin n) (Fin k) ℂ}
    {B : SquareMatrix k} (hV : Vᴴ * V = 1) (he : G*U = V*B) (F : SquareMatrix n) :
    sqVolume (F*G) U = sqVolume F V * sqVolume G U := by
  rw [sqVolume,Matrix.mul_assoc F G U,he,← Matrix.mul_assoc F V B,gram_mul,sqVolume,sqVolume,he,
    gram_mul,hV,det_one,Complex.one_re,one_mul]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
