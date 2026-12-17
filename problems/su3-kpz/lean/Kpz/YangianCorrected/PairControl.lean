import Kpz.YangianCorrected.PairCasimir

/-!
# Uniform spin bounds for the analytic crossing

Only the component norm of the smaller pair and the sum of the physical
component norms occur. Neither estimate involves the spectator dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


open scoped MatrixOrder ComplexOrder

lemma norm_spin (s : ℕ) (a : Fin 3) : ‖spin s a‖ ≤ ((s:ℝ)+1)/2 := by
  have hp (b : Fin 3) : 0 ≤ spin s b * spin s b := by
    simpa only [star_eq_conjTranspose,spin_hermitian] using star_mul_self_nonneg (spin s b)
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (single_le_sum (f:=fun b => spin s b * spin s b) (fun b _ => hp b) (mem_univ a)) (hp a)
  have heq : ((s:ℂ)*(s+2)/4) = (((s:ℝ)*(s+2)/4:ℝ):ℂ) := by push_cast; rfl
  rw [casimir,heq,norm_smul,norm_one,mul_one,Complex.norm_of_nonneg (by positivity)] at he
  have hs : ‖spin s a‖^2 ≤ (s:ℝ)*(s+2)/4 := by
    rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,spin_hermitian]
    exact he
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

lemma norm_embedding {β : Type} [Fintype β] [DecidableEq β]
    (f : Mat α →ₐ[ℂ] Mat β) (h : ∀ x, (f x)ᴴ = f xᴴ) (X : Mat α) : ‖f X‖ ≤ ‖X‖ := by
  let g : Mat α →⋆ₐ[ℂ] Mat β := { f with map_star' := fun x => (h x).symm }
  exact NonUnitalStarAlgHom.norm_apply_le g X

lemma norm_aux {β : Type} [Fintype β] [DecidableEq β] (X : Mat α) :
    ‖auxHom α β X‖ ≤ ‖X‖ := norm_embedding _ conjTranspose_auxHom X

lemma norm_site {β : Type} [Fintype β] [DecidableEq β] (X : Mat α) :
    ‖siteHom β α X‖ ≤ ‖X‖ := norm_embedding _ conjTranspose_siteHom X

lemma cartesian_add {B : Type} [Ring B] [Algebra ℂ B] (x y : Triple B) (a : Fin 3) :
    cartesian (x+y) a = cartesian x a + cartesian y a := by
  fin_cases a <;> simp [cartesian,axes,smul_add,smul_sub] <;> module

lemma cartesian_map {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x : Triple A) (a : Fin 3) :
    cartesian (f ∘ x) a = f (cartesian x a) := by
  fin_cases a <;> simp [cartesian,axes]

lemma auxiliary_eq (s t : ℕ) (a : Fin 3) :
    auxiliarySpin s t a = pair (spin s a) (spin t a) := by
  rw [auxiliarySpin,reg_eq,site_eq,cartesian_add,regSpin,sitSpin,cartesian_map,cartesian_map]
  rfl

lemma norm_auxiliary (hs : 2*t ≤ s) (ht : 2 ≤ t) (a : Fin 3) :
    ‖auxiliarySpin s t a‖ ≤ 2 * ((s:ℝ)-t) := by
  rw [auxiliary_eq,pair]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_aux _).trans (norm_spin _ _)) ((norm_site _).trans (norm_spin _ _))).trans ?_)
  have hh : 2 * (t:ℝ) ≤ s := by exact_mod_cast hs
  have hk : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  linarith

lemma norm_sector (hs : t ≤ s) (i : Fin (t+1)) : ‖sector s t i‖ ≤ 1 := by
  have he := CStarRing.norm_self_mul_star (x:=sector s t i)
  rw [sector_hermitian hs,(sector_resolution hs).orth,ite_eq_left rfl] at he
  nlinarith [norm_nonneg (sector s t i)]

lemma norm_panel (α : Type) [Fintype α] [DecidableEq α]
    (hs : t ≤ s) (i : Fin (t+1)) : ‖panel α s t i‖ ≤ 1 :=
  (norm_aux _).trans (norm_sector hs i)

end Kpz.Yangian.Corrected.Symmetric.Pair

