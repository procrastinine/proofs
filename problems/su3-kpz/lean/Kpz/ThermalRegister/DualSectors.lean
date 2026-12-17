import Kpz.ThermalRegister.Stochastic
import Kpz.ThermalCurrent.SectorOrder

/-!
# The permutation of sectors induced by the matrix adjoint

On a multiplicity-free register the adjoint can exchange sectors.
Reindexing the reverse matrix by this permutation suffices for
the column estimate. No assumption of self-dual constituents or
simplicity of the Casimir spectrum is needed.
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


variable (Sec) [Nonempty α]

namespace DualSectors

/-- Adjoint on both sides of a sector projection, hence complex-linear. -/
def conjugate (i : Fin (Sec.k+1)) : Module.End ℂ (Matrix α α ℂ) where
  toFun X := (Sec.P i Xᴴ)ᴴ
  map_add' X Y := by simp
  map_smul' z X := by simp

lemma covariant (i : Fin (Sec.k+1)) : Covariant A (conjugate (A:=A) Sec i) := by
  intro b
  apply LinearMap.ext
  intro X
  change (Sec.P i (adM (A.T b) X)ᴴ)ᴴ = adM (A.T b) (Sec.P i Xᴴ)ᴴ
  have he (Y : Matrix α α ℂ) : (adM (A.T b) Y)ᴴ = -adM (A.T b) Yᴴ := by
    rw [ad_apply,ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,A.herm,neg_sub]
  rw [he, map_neg, Sec.P_adM, conjTranspose_neg, he, neg_neg]

variable {Sec} {i j : Fin (Sec.k+1)}

lemma fixed {X : Matrix α α ℂ} (hn : Sec.P j (Sec.P i X)ᴴ ≠ 0) (Y : Matrix α α ℂ) :
    Sec.P j (Sec.P i Y)ᴴ = (Sec.P i Y)ᴴ := by
  obtain ⟨c,hc⟩ := (covariant (A:=A) Sec j).diagonal Sec i
  change ∀ T, (Sec.P j (Sec.P i T)ᴴ)ᴴ = c • Sec.P i T at hc
  have h₀ : c ≠ 0 := fun h => hn (by
    have he := congrArg Matrix.conjTranspose (hc X)
    simpa [h] using he)
  have hr := congrArg Matrix.conjTranspose (hc Y)
  rw [conjTranspose_conjTranspose,conjTranspose_smul] at hr
  apply smul_right_injective _ (star_ne_zero.mpr h₀)
  dsimp only
  rw [← map_smul, ← hr, Sec.P_idem]

lemma agree {X : Matrix α α ℂ} (hn : Sec.P j (Sec.P i X)ᴴ ≠ 0) (Y : Matrix α α ℂ) :
    Sec.P j Yᴴ = (Sec.P i Y)ᴴ := by
  have hn' : Sec.P i (Sec.P j Xᴴ)ᴴ ≠ 0 := by
    have hp : Covariant A (Sec.P i) := Sec.equivariant _
    have he := hp.interchange (covariant (A:=A) Sec j) Sec X
    change Sec.P i (Sec.P j Xᴴ)ᴴ = (Sec.P j (Sec.P i X)ᴴ)ᴴ at he
    rw [he]
    exact fun h => hn (by simpa using congrArg Matrix.conjTranspose h)
  have hv := congrArg Matrix.conjTranspose (fixed hn' Yᴴ)
  rw [conjTranspose_conjTranspose] at hv
  have hp : Covariant A (Sec.P i) := Sec.equivariant _
  have he := hp.interchange (covariant (A:=A) Sec j) Sec Y
  change Sec.P i (Sec.P j Yᴴ)ᴴ = (Sec.P j (Sec.P i Y)ᴴ)ᴴ at he
  rw [← hv, he, fixed hn,conjTranspose_conjTranspose]

variable (Sec)

lemma partner (i : Fin (Sec.k+1)) :
    ∃ j, ∀ X, Sec.P j Xᴴ = (Sec.P i X)ᴴ := by
  obtain ⟨X,hx⟩ := sector_witness Sec i
  by_cases h : ∀ j, Sec.P j (Sec.P i X)ᴴ = 0
  · have hz := Sec.sum_apply (Sec.P i X)ᴴ
    simp only [h,sum_const_zero] at hz
    exact False.elim (hx (by simpa using congrArg Matrix.conjTranspose hz.symm))
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,agree hj⟩

def perm : Equiv.Perm (Fin (Sec.k+1)) := by
  choose σ hσ using partner (A:=A) Sec
  have h : Function.Involutive σ := by
    intro i
    refine SectorOrder.unique Sec (LinearMap.ext fun X => ?_)
    simpa [hσ] using hσ (σ i) Xᴴ
  exact ⟨σ,σ,h,h⟩

lemma perm_star (i : Fin (Sec.k+1)) (X : Matrix α α ℂ) :
    Sec.P (perm (A:=A) Sec i) Xᴴ = (Sec.P i X)ᴴ := (partner Sec i).choose_spec X

lemma perm_zero : perm (A:=A) Sec 0 = 0 := by
  by_contra hn
  have he := perm_star (A:=A) Sec 0 1
  rw [conjTranspose_one, Sec.P_one hn, Sec.P_zero_apply, ← ntr, ntr_one,
    one_smul, conjTranspose_one] at he
  exact zero_ne_one he

lemma perm_dim (i : Fin (Sec.k+1)) :
    dim (A:=A) Sec (perm (A:=A) Sec i) = dim (A:=A) Sec i := by
  apply Complex.ofReal_injective
  rw [← projected_sum, ← projected_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
  rw [Equiv.prodComm_apply, ← unit_star, perm_star, pairing, pairing,
    conjTranspose_conjTranspose, Matrix.trace_mul_comm]

end DualSectors

end Kpz.ThermalRegister
