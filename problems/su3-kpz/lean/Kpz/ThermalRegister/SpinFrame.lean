import Kpz.ThermalRegister.SpinDrift

/-!
# The channel of a projected matrix-unit frame

Projecting all matrix units onto a register sector produces a
covariant channel. The same covariance holds with an arbitrary
spectator representation. This permits the use of a single highest
line when estimating traces of invariant products.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {β : Type} [Fintype β] [DecidableEq β]

def frame (F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Module.End ℂ (Matrix β β ℂ) :=
  ∑ p : α × α, LinearMap.mulLeft ℂ (F (unit p))ᴴ ∘ₗ LinearMap.mulRight ℂ (F (unit p))

lemma frame_apply (F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix β β ℂ) :
    frame F X = ∑ p : α × α, (F (unit p))ᴴ * X * F (unit p) := by
  simp only [frame,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,Matrix.mul_assoc]

lemma frame_resolution (F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix α α ℂ) :
    F X = ∑ p : α × α, pairing (unit p) X • F (unit p) := by
  rw [← show F (∑ p : α × α, pairing (unit p) X • unit p) =
      ∑ p : α × α, pairing (unit p) X • F (unit p) by rw [map_sum]; simp only [map_smul]]
  congr 1
  simp_rw [pairing_unit]
  simp only [Fintype.sum_prod_type,unit,Matrix.smul_single,smul_eq_mul,mul_one]
  exact Matrix.matrix_eq_sum_single _

lemma frame_pair (F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    {T : Matrix α α ℂ} (ht : Tᴴ = T) (X : Matrix β β ℂ) :
    (∑ p : α × α, (F (adM T (unit p)))ᴴ * X * F (unit p)) =
      ∑ p : α × α, (F (unit p))ᴴ * X * F (adM T (unit p)) := by
  have he (p q : α × α) : star (pairing (unit q) (adM T (unit p))) =
      pairing (unit p) (adM T (unit q)) := by
    rw [pairing_swap,ad_symm ht]
  simp_rw [frame_resolution F (adM T (unit _)),conjTranspose_sum,conjTranspose_smul,he,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]
  exact sum_comm

lemma frame_covariant (F : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    {T : Matrix α α ℂ} {D : Matrix β β ℂ} (ht : Tᴴ = T) (hd : Dᴴ = D)
    (hf : ∀ Y, F (adM T Y) = adM D (F Y)) (X : Matrix β β ℂ) :
    frame F (adM D X) = adM D (frame F X) := by
  have hj (Y : Matrix α α ℂ) :
      adM D (F Y)ᴴ = -(F (adM T Y))ᴴ := by
    rw [hf,ad_apply,ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      hd,neg_sub]
  rw [frame_apply,frame_apply,map_sum]
  simp_rw [ad_mul _ (_ * _) _, ad_mul _ (F (unit _))ᴴ X,hj,← hf,add_mul,neg_mul]
  rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,frame_pair F ht]
  abel

lemma sector_covariant (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    Covariant A (frame (Sec.P i)) := by
  intro b
  exact LinearMap.ext fun X =>
    frame_covariant (Sec.P i) (A.herm b) (A.herm b) (Sec.P_adM i b) X

def liftedFrame (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    Module.End ℂ (PairM α β) :=
  frame ((auxHom α β).toLinearMap ∘ₗ Sec.P i)

lemma lifted_apply (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) (Z : PairM α β) :
    liftedFrame (A:=A) Sec i Z =
      ∑ p : α × α, auxHom α β (Sec.P i (unit p))ᴴ * Z * auxHom α β (Sec.P i (unit p)) := by
  rw [liftedFrame,frame_apply]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,conjTranspose_auxHom]

lemma lifted_covariant (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (D : Rep S.𝔤 β) (b : Fin N) (Z : PairM α β) :
    liftedFrame (A:=A) Sec i (adM (siteL A b + siteR D b) Z) =
      adM (siteL A b + siteR D b) (liftedFrame (A:=A) Sec i Z) := by
  apply frame_covariant _ (A.herm b)
  · rw [conjTranspose_add,left_herm,siteR,conjTranspose_kronecker,D.herm,conjTranspose_one]
  · intro Y
    change auxHom α _ (Sec.P i (adM (A.T b) Y)) =
      adM (auxHom α β (A.T b) + siteHom α _ (D.T b)) (auxHom α _ (Sec.P i Y))
    rw [Sec.P_adM,ad_apply,ad_apply,map_sub,map_mul,map_mul,add_mul,mul_add,aux_site_comm]
    abel

end Casimir

end Kpz.ThermalRegister
