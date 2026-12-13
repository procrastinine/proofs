import Kpz.Profile.WaveEigenspaces
import Kpz.Profile.WaveTesting

/-!
# Casimir components of a joint observable

The projections on the auxiliary factor resolve the norm, the Casimir
energy and the matrix element of a shifted Casimir. These identities
apply to a site or an arbitrary spectator space.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable (A : Rep S.𝔤 α)

abbrev part (j : Mode A) : Module.End ℂ (Matrix (α × β) (α × β) ℂ) :=
  liftLin (component A j)

lemma part_sum (X : Matrix (α × β) (α × β) ℂ) : ∑ j, part A j X = X := by
  refine blkM_ext fun a b => ?_
  simp only [blkM_sum,part,liftLin_apply,blkM_liftL,component_sum]

lemma part_eigen (j : Mode A) (X : Matrix (α × β) (α × β) ℂ) :
    liftLin A.casL (part A j X) = (value A j:ℂ) • part A j X := by
  refine blkM_ext fun a b => ?_
  simp only [part,liftLin_apply,blkM_liftL,blkM_smul,Rep.casL_apply,component_eigen]

lemma part_orthogonal {i j : Mode A} (hij : i ≠ j)
    (X Y : Matrix (α × β) (α × β) ℂ) : pair (part A i X) (part A j Y) = 0 := by
  have h := lifted_symm A (part A i X) (part A j Y)
  rw [part_eigen,part_eigen,pair_smul,pair_smul_left,← sub_eq_zero,← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (fun he => hij (value_injective A he.symm)))

lemma part_pair (j : Mode A) (X Y : Matrix (α × β) (α × β) ℂ) :
    pair X (part A j Y) = pair (part A j X) (part A j Y) := by
  conv_lhs => rw [← part_sum A X,pair_sum_left]
  rw [Finset.sum_eq_single j]
  · intro i _ hi
    exact part_orthogonal A hi _ _
  · simp

lemma part_mass (X : Matrix (α × β) (α × β) ℂ) :
    ∑ j, hn (part A j X)^2 = hn X^2 := by
  simp_rw [← pair_self,← part_pair]
  rw [← pair_sum,part_sum]

lemma part_energy (X : Matrix (α × β) (α × β) ℂ) :
    ∑ j, value A j * hn (part A j X)^2 = pair X (liftLin A.casL X) := by
  conv_rhs => rhs; rw [← part_sum A X,map_sum]
  rw [pair_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part_eigen,pair_smul,part_pair,pair_self]

lemma part_residual (c : ℝ) (X Y : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ∑ j, (value A j - c)*pair (part A j X) (part A j Y) = pair X (residual A c Y) := by
  unfold residual
  conv_rhs => rhs; rw [← part_sum A Y,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  rw [pair_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part_eigen,pair_sub,pair_smul,pair_smul,part_pair A j X Y,sub_mul]

/-- The one-site transition weights for a unit input. The input itself
may be any unit vector in the chosen Casimir eigenspace. -/
def weights (A : Rep S.𝔤 α) (X : Matrix (α × Fin d) (α × Fin d) ℂ) (j : Mode A) :=
  hn (part A j X)^2 / d

lemma weight_nonneg (X : Matrix (α × Fin d) (α × Fin d) ℂ) (j : Mode A) :
    0 ≤ weights A X j := by unfold weights; positivity

lemma weight_mass (X : Matrix (α × Fin d) (α × Fin d) ℂ) (hx : hn X^2 = d) :
    ∑ j, weights A X j = 1 := by
  unfold weights
  rw [← Finset.sum_div,part_mass,hx,div_self (dimension_real S).ne']

variable {A} {c c₀ W : ℝ} {Y : Matrix α α ℂ}

lemma mean_casimir [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y) :
    let X := vcj (Rof A 2 c₀ W 0) Y
    ∑ j, weights A X j * value A j = c - c^2/(d*W^2) := by
  intro X
  simp only [weights,mul_comm _ (value A _),← mul_div_assoc,← Finset.sum_div,part_energy]
  rw [exact_drift hS hw hz hy hc]
  have hd := dimension_real S
  field_simp

theorem weighted_variance [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y)
    (hc₀ : 0 ≤ c) (hlarge : (d:ℝ)^2 ≤ W) (hsmall : 8*d*c ≤ W) :
    let X := vcj (Rof A 2 c₀ W 0) Y
    c^2 ≤ d^3*W*(1+c)*weightedVariance (weights A X) (value A) c := by
  intro X
  let B := Zof A 2 c₀ * (Y ⊗ₖ 1)
  refine tested_variance (q := fun j => hn (part A j B)^2)
    (r := fun j => pair (part A j B) (part A j X)) (dimension_real S) hc₀
    (weight_nonneg _ _) (value_nonneg _) (fun j => sq_nonneg _) ?_ ?_ ?_
  · intro j
    rw [weights,mul_div_cancel₀ _ (dimension_real S).ne']
    exact pair_squared _ _
  · rw [part_residual]
    exact interaction_covariance_lower hS hw hz hy hc hc₀ hlarge hsmall
  · rw [part_mass,part_energy]
    exact test_energy hS hw hz hy hc hc₀ hsmall

end Kpz.Profile.Casimir
