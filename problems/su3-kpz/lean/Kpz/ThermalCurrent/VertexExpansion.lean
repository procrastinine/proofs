import Kpz.ThermalCurrent.VertexCasimir

/-!
# Exact expansion of one Lax conjugation

A quadratic relation for the generator makes the difference of
conjugation and the identity a sum of two commutators. Under the
auxiliary trace only the double commutator contributes when the
physical spin commutes with the input.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Matrix (α × ι) (α × ι) ℂ} {U Y : Matrix ι ι ℂ}

section Change
variable {T Z : Matrix ι ι ℂ} {u w : ℝ}

theorem vertex_change (ht : T = ((Real.sqrt (u^2+w))⁻¹:ℂ) •
      ((u:ℂ) • 1 + Complex.I • Z))
    (hh : Zᴴ = Z) (hz : Z*Z = (w:ℂ) • 1) (hd : 0 < u^2+w) (B : Matrix ι ι ℂ) :
    Tᴴ * B * T - B =
      (Complex.I * u / ((u^2+w:ℝ):ℂ)) • adM B Z -
      ((1/(2*(u^2+w)):ℝ):ℂ) • adM Z (adM Z B) := by
  have ht' : Tᴴ = ((Real.sqrt (u^2+w))⁻¹:ℂ) • ((u:ℂ) • 1 - Complex.I • Z) := by
    rw [ht,conjTranspose_smul,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
      conjTranspose_one,hh]
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal,Complex.conj_I,
      neg_smul,sub_eq_add_neg]
  have hc : ((u^2+w:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : (((u^2+w)⁻¹:ℝ):ℂ) * ((u:ℂ)^2+w) = 1 := by
    rw [Complex.ofReal_inv, ← Complex.ofReal_pow,← Complex.ofReal_add,inv_mul_cancel₀ hc]
  have h₁ : (((u^2+w)⁻¹:ℝ):ℂ) * (Complex.I * u) = Complex.I * u / ((u^2+w:ℝ):ℂ) := by
    rw [Complex.ofReal_inv,mul_comm,div_eq_mul_inv]
  have h₂ : (((u^2+w)⁻¹:ℝ):ℂ) * (1/2:ℂ) = ((1/(2*(u^2+w)):ℝ):ℂ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.ofReal_ofNat,one_div,one_div,_root_.mul_inv_rev]
  rw [ht',ht,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    inv_sqrt_mul_inv_sqrt _ hd,sandwich _ _ _ _ hz,smul_sub,smul_add,smul_smul,
    smul_smul,smul_smul,he,h₁,h₂,one_smul,ad_apply,ad_apply,ad_apply]
  abel

theorem ad_affine (a b : ℂ) (B : Matrix ι ι ℂ) :
    adM (a • Z + b • 1) B = a • adM Z B := by
  rw [ad_apply, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, add_sub_add_right_eq_sub,
    ← smul_sub, ad_apply]

end Change

theorem vertex_trace {W : Fin N → Matrix ι ι ℂ}
    {T Z : Matrix (α × ι) (α × ι) ℂ} {u w κ c : ℝ}
    (ht : T = ((Real.sqrt (u^2+w))⁻¹:ℂ) • ((u:ℂ) • 1 + Complex.I • Z))
    (hh : Zᴴ = Z) (hz : Z*Z = (w:ℂ) • 1) (hd : 0 < u^2+w)
    (he : Z = (κ:ℂ) • vertexCoupling A W + (c:ℂ) • 1)
    (hw : VertexSpin G W) (hm : ∀ b, Commute M (siteHom α ι (W b))) :
    ptrA (Tᴴ * M * T - M) =
      ((κ^2 * G.Cadj / (2*(u^2+w)):ℝ):ℂ) • ∑ b, W b * vertexMoment M (A.T b) := by
  rw [vertex_change ht hh hz hd,ad_skew M Z,he,ad_affine,ad_affine,
    map_smul,← ptrAL_apply,map_sub,map_smul,map_neg,map_smul,map_smul,map_smul,map_smul,
    ptrAL_apply,ptrAL_apply,vertex_first A W hm,vertex_second A W hw hm]
  simp only [smul_zero,neg_zero,zero_sub,smul_neg,neg_neg,smul_smul]
  congr 1
  push_cast
  ring

end Kpz.ThermalCurrent
