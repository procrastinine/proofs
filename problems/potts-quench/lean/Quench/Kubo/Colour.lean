module

public import Quench.Kubo.SiteSignal

/-!
# Simultaneous rotation of the spin detector and preparation

Every permutation of the colours preserves the Hamiltonian and the
Gibbs experiment, including at nonzero field.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

open Twist

omit [Nonempty C] in
theorem colour_H (σ : Equiv.Perm C) (n : ℕ) :
    reindexAlgEquiv ℝ ℝ (global (Fin n) σ) (H (finRotate n)) = H (finRotate n) := by
  ext b a
  change H (finRotate n) ((global (Fin n) σ).symm b) ((global (Fin n) σ).symm a) = _
  have he (a : Fin n → C) (i : Fin n) : (global (Fin n) σ).symm a i = σ.symm (a i) := rfl
  simp only [H,recolour,δ,he,Equiv.apply_eq_iff_eq]

omit [Nonempty C] in
theorem colour_site (σ : Equiv.Perm C) (j : Fin n) (f : C → ℝ) :
    reindexAlgEquiv ℝ ℝ (global (Fin n) σ) (Twist.site j f) = Twist.site j (f ∘ σ.symm) := by
  ext b a
  change (Twist.site j f) ((global (Fin n) σ).symm b) ((global (Fin n) σ).symm a) = _
  rw [Twist.site,Twist.site,diagonal_apply,diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]
  rfl

omit [Nonempty C] in
theorem colour_evolve (σ : Equiv.Perm C) (n : ℕ) (t : ℝ) :
    reindexAlgEquiv ℂ ℂ (global (Fin n) σ) (unitary C n t) = unitary C n t := by
  rw [unitary,reindex_exp,map_smul,reindex_complex,colour_H]

variable [NeZero n]

theorem colour_released (σ : Equiv.Perm C) (β t : ℝ) (f : C → ℝ) (A : Matrix X X ℝ) :
    released β t (f ∘ σ.symm) n (reindexAlgEquiv ℝ ℝ (global (Fin n) σ) A) =
      released β t f n A := by
  have h₁ : prepared β (reindexAlgEquiv ℝ ℝ (global (Fin n) σ) A) =
      reindexAlgEquiv ℝ ℝ (global (Fin n) σ) (prepared β A) := by
    rw [prepared,prepared,reindex_exp,map_smul,map_add,map_sub,map_smul,map_one,colour_H]
  rw [released_eq,released_eq,h₁,reindex_trace,observe_apply,observe_apply]
  conv_rhs =>
    lhs
    arg 1
    rw [← reindex_trace (global (Fin n) σ)]
  rw [map_mul,map_mul,map_mul,colour_evolve,colour_evolve,reindex_complex,
    reindex_complex,colour_site]

theorem colour_localized (σ : Equiv.Perm C) (β t : ℝ) (f g : C → ℝ) (j : Fin n) :
    localized β t (f ∘ σ.symm) (g ∘ σ.symm) n j.val = localized β t f g n j.val := by
  funext h
  rw [localized_eq,localized_eq,← colour_site,← map_smul,colour_released]

theorem colour_indicator (σ : Equiv.Perm C) (β t : ℝ) (j : Fin n) (a b : C) :
    localized β t (δ (σ a)) (δ (σ b)) n j.val = localized β t (δ a) (δ b) n j.val := by
  have hd (a : C) : δ (σ a) = (δ a) ∘ σ.symm := by
    ext x
    simp [δ,Equiv.eq_symm_apply]
  rw [hd,hd,colour_localized]

end Quench.Potts.Kubo
end
