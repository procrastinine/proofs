import Kpz.ThermalRegister.SpinEnergy

/-!
# One-step control of the register Casimir

On a nonzero projected output, the total Casimir is the input
eigenvalue and the register Casimir is the output eigenvalue.
The remaining site cost only depends on the physical representation.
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

def jumpFactor (S : Setting N d) := 2 + 8*(N*S.V.cT)

lemma jumpFactor_lower (S : Setting N d) : 2 ≤ jumpFactor S := by
  have := S.cV_pos
  exact le_add_of_nonneg_right (by positivity)

lemma left_laplace (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (j : Fin (Sec.k+1)) (Z : PairM α ι) :
    laplace (siteL A) (liftL (Sec.P j) Z) = (e j:ℂ) • liftL (Sec.P j) Z := by
  apply blkM_ext
  intro x y
  have he (T : Matrix α α ℂ) (M : PairM α ι) :
      blkM (adM (T ⊗ₖ 1) M) x y = adM T (blkM M x y) := by
    rw [ad_apply,ad_apply,blkM_sub,blkM_kron_mul,blkM_mul_kron]
  simp only [laplace,blkM_sum,siteL,he,blkM_liftL,blkM_smul]
  exact hc _ _

lemma combined_laplace (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i j : Fin (Sec.k+1)) (Y : Matrix α α ℂ) :
    laplace (fun b => siteL A b + siteR S.V b) (liftL (Sec.P j) (vcj R.R (Sec.P i Y))) =
      (e i:ℂ) • liftL (Sec.P j) (vcj R.R (Sec.P i Y)) := by
  have h := congrArg (liftLin (Sec.P j) ∘ₗ vcj R.R) (hc i Y)
  change liftLin (Sec.P j) (vcj R.R (∑ b, adM (A.T b) (adM (A.T b) (Sec.P i Y)))) = _ at h
  simp only [LinearMap.comp_apply,map_sum,map_smul,liftLin_apply,
    vcj_adM (D:=S.V.T) R.unit_left R.unit_right (fun b => (hr b).eq), liftL_adM] at h
  exact h

lemma jump_witness (i j : Fin (Sec.k+1)) (h : chain (A:=A) Sec R i j ≠ 0) :
    ∃ X, liftL (Sec.P j) (vcj R.R (Sec.P i X)) ≠ 0 := by
  by_contra! hz
  simp only [vcj_apply] at hz
  exact h (by simp [chain,LaxData.pjl,hz])

lemma jump_raw (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i j : Fin (Sec.k+1)) (h : chain (A:=A) Sec R i j ≠ 0) :
    e j ≤ 2 * e i + 8*(N*S.V.cT) := by
  obtain ⟨Y,hY⟩ := jump_witness i j h
  let Z := liftL (Sec.P j) (vcj R.R (Sec.P i Y))
  let C := (N:ℝ) * S.V.cT
  have hZ : 0 < hn Z := lt_of_le_of_ne (hn_nonneg _) (fun h => hY (hn_eq_zero h.symm))
  have hl (b : Fin N) : (siteL (κ:=Fin d) A b)ᴴ = siteL A b := by
    rw [siteL,conjTranspose_kronecker,A.herm,conjTranspose_one]
  have hd (b : Fin N) : (siteR (ι:=α) S.V b)ᴴ = siteR S.V b := by
    rw [siteR,conjTranspose_kronecker,S.V.herm,conjTranspose_one]
  have ht (b : Fin N) : (siteL A b + siteR S.V b)ᴴ = siteL A b + siteR S.V b := by
    rw [conjTranspose_add,hl,hd]
  have hv : ∑ b, siteR (ι:=α) S.V b * siteR S.V b = (C:ℂ) • 1 := by
    change ∑ b, siteHom α _ (S.V.T b) * siteHom α _ (S.V.T b) = _
    simp only [← map_mul,← map_sum,generator_casimir,map_smul,map_one]
    rfl
  have he := energy_compare (siteL A) (siteR S.V) Z
  rw [eigen_energy hl (left_laplace hc j _),eigen_energy ht (combined_laplace hr hc i j Y)] at he
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hZ)
  change e j * hn Z^2 ≤ (2*e i + 8*C)*hn Z^2
  linarith [energy_bound hd hv Z]

theorem jump (hr : Rotates R A S.V)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i j : Fin (Sec.k+1)) (h : chain (A:=A) Sec R i j ≠ 0) :
    1+e j ≤ jumpFactor S * (1+e i) := by
  have hi := eigen_nonneg hc i
  have h₁ := jumpFactor_lower S
  have h₂ := jump_raw hr hc i j h
  rw [mul_add,mul_one]
  exact le_trans (by unfold jumpFactor; linarith : 1+e j ≤ jumpFactor S + 2 * e i)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hi))

end Casimir

end Kpz.ThermalRegister
