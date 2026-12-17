import Kpz.ThermalRegister.SpinPairing

/-!
# Matrix elements of the mixed Casimir

The weight X has zero partial trace and its register Casimir is
the adjoint eigenvalue. Orthogonality on the physical site fixes
the norms of X times a register input and of its commutator.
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

variable [Nonempty α] [NeZero d]

theorem left_herm (A : Rep S.𝔤 α) (b : Fin N) :
    (siteL (κ:=ι) A b)ᴴ = siteL A b := by
  rw [siteL,conjTranspose_kronecker,A.herm,conjTranspose_one]

theorem pair_laplace (A : Rep S.𝔤 α) :
    laplace (siteL A) (Xof A) = (S.𝔤.Cadj:ℂ) • Xof A := by
  have hl (Y : Matrix α α ℂ) (B : One d) (i : Fin N) :
      adM (siteL A i) (Y ⊗ₖ B) = adM (A.T i) Y ⊗ₖ B := by
    rw [ad_apply,siteL,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,ad_apply,sub_kron]
  simp only [laplace,Xof,map_sum,hl]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_kron]
  change A.cas (A.T i) ⊗ₖ S.V.T i = _
  rw [A.cas_T,smul_kronecker]

theorem ip_aux (X : Matrix α α ℂ) (Z : PairM α (Fin d)) :
    ip (auxHom α (Fin d) X) Z = d * ip X (trR Z) := by
  rw [ip,ip,pairing,pairing,conjTranspose_auxHom,auxHom_apply,trace_kron_mul,
    Fintype.card_fin, ← Complex.ofReal_natCast,Complex.re_ofReal_mul]

theorem pair_zero (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :
    ip (Xof A * auxHom α _ Y) (auxHom α _ Y) = 0 := by
  rw [ip_comm,ip_aux,auxHom_apply,trR_mul_kron,trR_Xof]
  simp [ip,pairing]

theorem pair_product (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :
    hn (Xof A * auxHom α _ Y)^2 = S.V.cT * (N*A.cT) * ((d:ℝ)*hn Y^2) := by
  have hs : trR (Xof A * Xof A) =
      ((S.V.cT:ℂ) * ((N*A.cT:ℝ):ℂ)) • (1:Matrix α α ℂ) := by
    change trR (Xof A * ∑ b, A.T b ⊗ₖ S.V.T b) = _
    rw [trR_Xof_mul_sum, generator_casimir,smul_smul]
  rw [← ip_self,ip_left,Xof_herm,ip_aux,← Matrix.mul_assoc,auxHom_apply,
    trR_mul_kron,hs,smul_mul_assoc,Matrix.one_mul,← Complex.ofReal_mul,ip_scale',ip_self]
  ring

theorem pair_gradient (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    hn (adM (Xof A) (auxHom α _ Y))^2 = S.V.cT * c * ((d:ℝ)*hn Y^2) := by
  rw [← ip_self,ip_ad (Xof_herm A),ip_aux,ad_apply,ad_apply,auxHom_apply,trR_double_comm,
    hy,smul_smul,← Complex.ofReal_mul,ip_scale',ip_self]
  ring

theorem sum_inner (A : Rep S.𝔤 α) (Y : Matrix α α ℂ)
    (hy : A.cas Y = (c:ℂ) • Y) :
    ∑ b, hn (adM (A.T b) Y)^2 = c * hn Y^2 :=
  eigen_energy A.herm (show laplace A.T Y = _ from hy)

theorem sum_second_inner (A : Rep S.𝔤 α) (Sec : LaxData.Sectors A.T)
    (e : Fin (Sec.k+1) → ℝ) (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    ∑ b, ∑ a, hn (adM (A.T a) (adM (A.T b) Y))^2 = (e i)^2 * hn Y^2 := by
  have he (b : Fin N) :
      A.cas (adM (A.T b) Y) = (e i:ℂ) • adM (A.T b) Y := by
    simpa only [Sec.P_adM,hy] using hc i (adM (A.T b) Y)
  have he' : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  simp only [sum_inner A _ (he _),← Finset.mul_sum,sum_inner A Y he',sq (e i),mul_assoc]

end Casimir

end Kpz.ThermalRegister
