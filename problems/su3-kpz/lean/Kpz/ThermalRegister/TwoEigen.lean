import Kpz.LaxFamily.SectorChain
import Kpz.Yangian.Rigidity

/-!
# Casimir identity for a two-eigenvalue scattering vertex

On a register operator tensored with a physical spin, the interaction
`mix` uses the adjoint representation on the register and the left
action on the site. The full quadratic Casimir commutes with the
invariant Lax operator. This gives a local transpose calculation
using only one physical site.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


/-- Joint matrices on the register and a single site. -/
abbrev Cell (α : Type) (d : ℕ) := Matrix (α × Fin d) (α × Fin d) ℂ

/-- The register generators acting on the two factors. -/
def leftSpin (a : Fin N) : Cell α d := auxHom α _ (A.T a)

/-- The site generators acting on the two factors. -/
def rightSpin (S : Setting N d) (α : Type) [Fintype α] [DecidableEq α] (a : Fin N) :
    Cell α d := siteHom α _ (S.V.T a)

/-- Quadratic Casimir of the conjugation action on the register. -/
def jointCas : Module.End ℂ (Cell α d) where
  toFun X := ∑ a, adM (leftSpin A a) (adM (leftSpin A a) X)
  map_add' X Y := by simp only [map_add, sum_add_distrib]
  map_smul' c X := by simp only [map_smul, RingHom.id_apply, smul_sum]

/-- Interaction of the conjugation action on the register with the site. -/
def mix : Module.End ℂ (Cell α d) where
  toFun X := ∑ a, rightSpin S α a * adM (leftSpin A a) X
  map_add' X Y := by simp only [map_add, mul_add, sum_add_distrib]
  map_smul' c X := by simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_sum]

theorem jointCas_apply (M : Cell α d) :
    jointCas A M = ∑ a, adM (leftSpin A a) (adM (leftSpin A a) M) := rfl

theorem mix_apply (M : Cell α d) :
    mix A M = ∑ a, rightSpin S α a * adM (leftSpin A a) M := rfl

theorem jointCas_kron (X : Matrix α α ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    jointCas A (X ⊗ₖ Y) = A.cas X ⊗ₖ Y := by
  simp only [jointCas_apply, leftSpin, auxHom_apply, ad_apply, mul_sub, sub_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Rep.cas, sum_kron, sub_kron]

theorem jointCas_Xof : jointCas A (Xof A) = (S.𝔤.Cadj:ℂ) • Xof A := by
  simp only [Xof, map_sum, jointCas_kron, A.cas_T, smul_kronecker, smul_sum]

theorem jointCas_Zof (κ c : ℝ) :
    jointCas A (Zof A κ c) = (S.𝔤.Cadj:ℂ) • (Zof A κ c - (c:ℂ) • 1) := by
  have h : jointCas A 1 = 0 := by simp [jointCas_apply, ad_apply]
  rw [Zof_eq, map_add, map_smul, map_smul, jointCas_Xof, h, smul_zero, add_zero,
    add_sub_cancel_right, smul_comm]

theorem mix_aux (X : Matrix α α ℂ) :
    mix A (auxHom α _ X) = adM (Xof A) (auxHom α _ X) := by
  simp only [mix_apply, rightSpin, leftSpin, auxHom_apply, siteHom_apply, ad_apply,
    mul_sub, Xof, sum_mul, mul_sum, ← sum_sub_distrib, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem mix_comm (κ c : ℝ) (X : Matrix α α ℂ) :
    Zof A κ c * auxHom α _ X - auxHom α _ X * Zof A κ c =
      (κ:ℂ) • mix A (auxHom α _ X) := by
  rw [mix_aux, ad_apply, Zof_eq, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, one_mul, mul_one, add_sub_add_right_eq_sub, smul_sub]

theorem mix_right (X : Matrix α α ℂ) (Y : Cell α d) :
    mix A (auxHom α _ X * Y) =
      mix A (auxHom α _ X) * Y + auxHom α _ X * mix A Y := by
  simp only [mix_apply, ad_mul, rightSpin, mul_add, sum_mul, mul_sum,
    sum_add_distrib, ← Matrix.mul_assoc, aux_site_comm]

theorem ad_Zof (κ c : ℝ) (a : Fin N) :
    adM (leftSpin A a) (Zof A κ c) = -adM (rightSpin S α a) (Zof A κ c) := by
  have h : adM (leftSpin A a + rightSpin S α a) (Zof A κ c) = 0 :=
    ad_eq_zero (Zof_comm_of A κ c _ (Xof_comm_E A a)).symm
  rw [ad_apply, add_mul, mul_add, add_sub_add_comm, ← ad_apply, ← ad_apply] at h
  exact eq_neg_of_add_eq_zero_left h

theorem jointCas_site (κ c : ℝ) :
    jointCas A (Zof A κ c) =
      ∑ a, adM (rightSpin S α a) (adM (rightSpin S α a) (Zof A κ c)) := by
  rw [jointCas_apply]
  refine sum_congr rfl fun a _ => ?_
  have h : leftSpin A a * rightSpin S α a = rightSpin S α a * leftSpin A a :=
    aux_site_comm _ _
  rw [ad_Zof, map_neg, ad_comm h, ad_Zof, map_neg, neg_neg]

theorem twice_mix_Zof (κ c : ℝ) :
    (2:ℂ) • mix A (Zof A κ c) = -jointCas A (Zof A κ c) := by
  let Z := Zof A κ c
  obtain ⟨z,hz⟩ := site_casimir S.V
  have hh : (∑ a, rightSpin S α a * rightSpin S α a) = z • 1 := by
    simp only [rightSpin, ← map_mul, ← map_sum, hz, map_smul, map_one]
  have hc : (∑ a, rightSpin S α a * rightSpin S α a) * Z =
      Z * ∑ a, rightSpin S α a * rightSpin S α a := by
    rw [hh, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  rw [sum_mul, mul_sum] at hc
  simp only [Z, ← Matrix.mul_assoc] at hc
  rw [jointCas_site, mix_apply]
  simp only [ad_Zof]
  simp only [ad_apply, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul,
    sum_neg_distrib, sum_sub_distrib, ← Matrix.mul_assoc, two_smul]
  rw [hc]
  abel

theorem casimir_Zof (κ c : ℝ) (Y : Cell α d) :
    jointCas A (Zof A κ c * Y) + (2:ℂ) • mix A (Zof A κ c * Y) =
      Zof A κ c * (jointCas A Y + (2:ℂ) • mix A Y) := by
  let Z := Zof A κ c
  have h (a : Fin N) :
      adM (leftSpin A a) (adM (leftSpin A a) (Z * Y)) +
        (2:ℂ) • (rightSpin S α a * adM (leftSpin A a) (Z * Y)) =
      (adM (leftSpin A a) (adM (leftSpin A a) Z) +
        (2:ℂ) • (rightSpin S α a * adM (leftSpin A a) Z)) * Y +
      Z * (adM (leftSpin A a) (adM (leftSpin A a) Y) +
        (2:ℂ) • (rightSpin S α a * adM (leftSpin A a) Y)) := by
    rw [ad_mul, map_add, ad_mul, ad_mul, show adM (leftSpin A a) Z =
      -adM (rightSpin S α a) Z from ad_Zof A κ c a]
    simp only [two_smul, ad_apply]
    noncomm_ring
  have hd := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun a _ => h a)
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, ← smul_sum, ← jointCas_apply,
    ← mix_apply] at hd
  rw [show (2:ℂ) • mix A Z = -jointCas A Z from twice_mix_Zof A κ c, add_neg_cancel,
    zero_mul, zero_add] at hd
  exact hd

end Kpz.ThermalRegister
