import Kpz.ThermalRegister.CenteredFrame

/-!
# Derivatives of sector operators

Applying the Casimir to the identity resolution of a sector
gives the total squared derivative as a scalar matrix.
The positive-grade projection can only decrease this norm.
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

variable {s : ℝ} {x : Fin N → ℝ} {p : One N}

variable (i : Fin (Sec.k+1)) {H W : Matrix α α ℂ}
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
  (ha : 0 < N*A.cT)

lemma cas_product (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :
    A.cas (Yᴴ*Y) = (A.cas Y)ᴴ*Y + Yᴴ*A.cas Y -
      (2:ℂ) • ∑ a, (adM (A.T a) Y)ᴴ * adM (A.T a) Y := by
  rw [← A.cas_conjTranspose]
  change laplace A.T _ = laplace A.T _ * _ + _ * laplace A.T _ - _
  rw [laplace,laplace,laplace,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hh : (adM (A.T a) Y)ᴴ = -adM (A.T a) Yᴴ := by
    rw [ad_apply,ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,A.herm,neg_sub]
  rw [ad_mul,map_add,ad_mul,ad_mul,hh,neg_mul,two_smul]
  abel

include he in
lemma frame_gradient :
    ∑ p, ∑ a, (adM (A.T a) (Sec.P i (unit p)))ᴴ * adM (A.T a) (Sec.P i (unit p)) =
      ((e i*intensity (A:=A) Sec i:ℝ):ℂ) • 1 := by
  have h₀ : ∑ p, A.cas ((Sec.P i (unit p))ᴴ * Sec.P i (unit p)) = 0 := by
    have hs : ∑ p, A.cas ((Sec.P i (unit p))ᴴ * Sec.P i (unit p)) =
        laplace A.T (∑ p, (Sec.P i (unit p))ᴴ * Sec.P i (unit p)) := by
      change ∑ p, laplace A.T _ = _
      simp only [laplace,map_sum]
      exact sum_comm
    rw [hs,frame_unital,laplace]
    simp [ad_apply]
  simp only [cas_product,he,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    smul_mul_assoc,mul_smul_comm,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,
    frame_unital,smul_smul] at h₀
  apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  rw [← sub_eq_zero.mp h₀,two_smul,Complex.ofReal_mul]

lemma projected_square {M : One N} (hh : Mᴴ=M) (hi : M*M=M)
    (X : Fin N → Matrix α α ℂ) : ∑ a, hn (∑ b, M a b • X b)^2 ≤ ∑ b, hn (X b)^2 := by
  let Y := fun a => ∑ b, M a b • X b
  have ht : ∑ a, pairing (Y a) (Y a) = ∑ b, pairing (X b) (Y b) := by
    have h (a : Fin N) : pairing (Y a) (Y a) =
        ∑ b, pairing (X b) (star (M a b) • Y a) := by
      conv_lhs => lhs; unfold Y
      simp only [pairing_sum,pairing_smul,pairing_smul']
    have hv (b : Fin N) : ∑ a, star (M a b) • Y a = Y b := by
      simp only [Y,Finset.smul_sum,smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      simp only [← conjTranspose_apply (M:=M),hh]
      rw [← Finset.sum_smul,← Matrix.mul_apply,hi]
    simp_rw [h]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by rw [← pairing_sum',hv]
  have he := congrArg Complex.re ht
  rw [Complex.re_sum,Complex.re_sum] at he
  change ∑ a, ip (Y a) (Y a) = ∑ b, ip (X b) (Y b) at he
  simp only [ip_self] at he
  have hp := sum_nonneg (s:=univ) (fun b _ => sq_nonneg (hn (X b-Y b)))
  simp only [sq_sub,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at hp
  change ∑ a, hn (Y a)^2 ≤ _
  linarith

include he in
lemma row_gradient (B : Rep S.𝔤 (Fin N))
    (hw : B.act x*B.act x*B.act x=B.act x) (a : Fin N) (V : Matrix α α ℂ) :
    ∑ p, hn ((adM (up A B x a) (Sec.P i (unit p))ᴴ)ᴴ * V)^2 ≤
        e i*intensity (A:=A) Sec i*hn V^2 := by
  have hh := posGrade_herm (B.act_herm x)
  have h₁ (Y : Matrix α α ℂ) :
      hn ((adM (up A B x a) Yᴴ)ᴴ * V)^2 ≤ ∑ b, hn (adM (A.T b) Y * V)^2 := by
    have hz : (adM (up A B x a) Yᴴ)ᴴ * V =
        -(∑ b, posGrade (B.act x) a b • (adM (A.T b) Y * V)) := by
      have he (b : Fin N) : star (posGrade (B.act x) b a) = posGrade (B.act x) a b := by
        rw [← conjTranspose_apply,hh]
      simp only [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
        up,part_apply,conjTranspose_sum,conjTranspose_smul,A.herm,he,Finset.sum_mul,
        Finset.mul_sum,smul_mul_assoc,mul_smul_comm,sub_mul,smul_sub,sum_sub_distrib]
      abel
    rw [hz,hn_neg]
    exact (single_le_sum
      (f:=fun t => hn (∑ b, posGrade (B.act x) t b • (adM (A.T b) Y * V))^2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans
        (projected_square hh (posGrade_idem hw) _)
  refine (sum_le_sum fun p _ => h₁ (Sec.P i (unit p))).trans_eq ?_
  simp_rw [frame_energy]
  rw [← ip_sum',← Finset.sum_mul,frame_gradient i he,smul_mul_assoc,Matrix.one_mul,
    ip_scale',ip_self]

end Casimir

end Kpz.ThermalRegister
