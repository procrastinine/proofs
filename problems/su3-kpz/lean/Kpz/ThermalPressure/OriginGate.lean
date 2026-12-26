import Kpz.ThermalPressure.OriginTail
import Kpz.YangianEnergy.Swap
import Kpz.Rows.Symmetry

/-!
# Sweeps under a change of the auxiliary space

The finite sweep of a gate is unchanged when the auxiliary space is replaced by a unitarily
equivalent one. When the auxiliary space is a copy of a site, conjugation by the exchange of the
two spaces takes an operator on the auxiliary space to the site.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

variable {d r : ℕ}

section Transfer

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Changing the auxiliary space commutes with placing a gate at a site. -/
lemma thA_transfer (Ψ : Matrix ι κ ℂ) (X : Matrix (κ × Fin d) (κ × Fin d) ℂ) (j : Fin r) :
    thA j ((Ψ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * X * (Ψᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))) =
      (Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)) * thA j X *
        (Ψᴴ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)) := by
  have key (σ : Cfg d r) (f : Cfg d r → ℂ) (P : Cfg d r → Prop) [DecidablePred P] :
      ∑ x, (if P x then (if σ = x then f x else 0) else 0) = if P σ then f σ else 0 := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  ext ⟨a, σ⟩ ⟨a', σ'⟩
  simp only [thA_apply, thF, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, key]
  split_ifs with h
  · rfl
  · simp

variable {Ψ : Matrix ι κ ℂ}

omit [DecidableEq ι] [Fintype κ] in
lemma kron_one_unit {β : Type} [Fintype β] [DecidableEq β] (hΨ : Ψᴴ * Ψ = 1) :
    (Ψ ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (Ψ ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hΨ,conjTranspose_one,Matrix.one_mul,
    one_kronecker_one]

omit [Fintype ι] [DecidableEq κ] in
lemma kron_one_unit' {β : Type} [Fintype β] [DecidableEq β] (hΨ : Ψ * Ψᴴ = 1) :
    (Ψ ⊗ₖ (1 : Matrix β β ℂ)) * (Ψ ⊗ₖ (1 : Matrix β β ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hΨ,conjTranspose_one,Matrix.one_mul,
    one_kronecker_one]

lemma UgOf_transfer (hΨ : Ψᴴ * Ψ = 1) (hΨ' : Ψ * Ψᴴ = 1) (X : Matrix (κ × Fin d) (κ × Fin d) ℂ) :
    UgOf (r := r) ((Ψ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * X * (Ψ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ) =
      (Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)) * UgOf X *
        (Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ := by
  unfold UgOf
  induction (lI r) with
  | nil => simp [kron_one_unit' hΨ']
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih,conjTranspose_kronecker,
      conjTranspose_one,thA_transfer,conjTranspose_kronecker,conjTranspose_one]
    have h := kron_one_unit (β := Cfg d r) hΨ
    rw [conjTranspose_kronecker,conjTranspose_one] at h
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Ψᴴ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)),h,Matrix.one_mul]

lemma site_transfer (hΨ : Ψᴴ * Ψ = 1) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ))ᴴ * siteHom ι (Cfg d r) Y *
      (Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)) = siteHom κ (Cfg d r) Y := by
  rw [siteHom_apply,siteHom_apply,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.mul_one,hΨ,Matrix.one_mul,Matrix.mul_one]

lemma card_transfer (hΨ : Ψᴴ * Ψ = 1) (hΨ' : Ψ * Ψᴴ = 1) : Fintype.card ι = Fintype.card κ := by
  have h := Matrix.trace_mul_comm Ψᴴ Ψ
  rw [hΨ,hΨ',trace_one,trace_one] at h
  exact_mod_cast h.symm

lemma ptrA_transfer {β : Type} [Fintype β] [DecidableEq β] (hΨ : Ψᴴ * Ψ = 1)
    (hΨ' : Ψ * Ψᴴ = 1) (M : Matrix (κ × β) (κ × β) ℂ) :
    ptrA ((Ψ ⊗ₖ (1 : Matrix β β ℂ)) * M * (Ψ ⊗ₖ (1 : Matrix β β ℂ))ᴴ) = ptrA M := by
  have hc := card_transfer hΨ hΨ'
  ext c c'
  simp only [ptrA,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,conjTranspose_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,hc]
  congr 1
  have e (b b' : κ) : ∑ a, star (Ψ a b') * Ψ a b = if b' = b then 1 else 0 := by
    have := congrFun (congrFun hΨ b') b
    rwa [Matrix.mul_apply,Matrix.one_apply] at this
  have h1 (a : ι) (x : κ) : ∑ x_1, (∑ x_2, Ψ a x_2 * M (x_2, c) (x, x_1)) *
      star (if c' = x_1 then Ψ a x else 0) = ∑ x_2, Ψ a x_2 * M (x_2, c) (x, c') * star (Ψ a x) := by
    rw [Finset.sum_eq_single c']
    · simp [Finset.sum_mul]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [h1]
  calc
    _ = ∑ x, ∑ x_2, M (x_2, c) (x, c') * ∑ a, star (Ψ a x) * Ψ a x_2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x_2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      simp only [e,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- The finite sweep does not change when the auxiliary space is replaced by a unitarily
equivalent one. -/
theorem TcOf_transfer (hΨ : Ψᴴ * Ψ = 1) (hΨ' : Ψ * Ψᴴ = 1) (X : Matrix (κ × Fin d) (κ × Fin d) ℂ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    TcOf ((Ψ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * X * (Ψ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ) Y =
      TcOf X Y := by
  unfold TcOf
  rw [UgOf_transfer hΨ hΨ']
  set K := Ψ ⊗ₖ (1 : Matrix (Cfg d r) (Cfg d r) ℂ)
  have e : (K * UgOf X * Kᴴ)ᴴ * siteHom ι (Cfg d r) Y * (K * UgOf X * Kᴴ) =
      K * ((UgOf X)ᴴ * (Kᴴ * siteHom ι (Cfg d r) Y * K) * UgOf X) * Kᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [e,site_transfer hΨ,ptrA_transfer hΨ hΨ']

end Transfer

section Exchange

lemma swap_aux (A : Matrix (Fin d) (Fin d) ℂ) :
    swapM * auxHom (Fin d) (Fin d) A * swapM = siteHom (Fin d) (Fin d) A := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  rw [Matrix.mul_assoc,swapM_mul_apply,mul_swapM_apply,auxHom_apply,siteHom_apply,kronecker_apply,
    kronecker_apply]
  exact mul_comm _ _

end Exchange

end Kpz.ThermalPressure.Origin
