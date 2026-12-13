module

public import Mbl.Localization.Heavy.Rotation
public import Mbl.Memory.Barrier
public import Mbl.Memory.Division

/-!
# Spatial support of the large-field rotation

Support in a product basis is preserved by adjoints, products and
norm limits. In particular a generator supported on a neighborhood
gives a unitary acting on exactly that neighborhood.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Filter Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} {σ : I → Type*} {S T : Finset I} {A B : Op σ}

lemma supported_adjoint (ha : OnSites S A) : OnSites S (star A) where
  support x y hn := (ha.support y x (fun he => hn (by simp [Matrix.star_apply, he]))).symm
  fixed g hg x y := by simp only [Matrix.star_apply, ha.fixed g hg]

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

omit [DecidableEq I] [∀ i, Fintype (σ i)] in
lemma supported_one (S : Finset I) : OnSites S (1 : Op σ) where
  support x y hn := by
    have he : x = y := by
      by_contra h
      exact hn (one_apply_ne h)
    subst y
    exact fun _ _ => rfl
  fixed g hg x y := by
    have he : relabel g x = relabel g y ↔ x = y := (Equiv.piCongrRight g).injective.eq_iff
    simp [Matrix.one_apply, he]

lemma supported_pow (ha : OnSites S A) (n : ℕ) : OnSites S (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact supported_one _
  | succ n ih => rw [pow_succ]; exact ih.mul ha

omit [DecidableEq I] [∀ i, DecidableEq (σ i)] in
lemma supported_limit {J : Type*} {l : Filter J} [l.NeBot] {f : J → Op σ}
    (ht : Filter.Tendsto f l (𝓝 A)) (hf : ∀ n, OnSites S (f n)) : OnSites S A := by
  have hc (x y) : Filter.Tendsto (fun n => f n x y) l (𝓝 (A x y)) :=
    (Matrix.entryLinearMap ℂ ℂ x y).toContinuousLinearMap.continuous.continuousAt.tendsto.comp ht
  constructor
  · intro x y hn
    by_contra h
    have hz : ∀ n, f n x y = 0 :=
      fun n => by_contra fun hh => h ((hf n).support x y hh)
    exact hn (tendsto_nhds_unique (hc x y) (tendsto_const_nhds.congr fun n => (hz n).symm))
  · intro g hg x y
    exact tendsto_nhds_unique (hc _ _) ((hc x y).congr fun n => ((hf n).fixed g hg x y).symm)

theorem supported_exp (ha : OnSites S A) : OnSites S (NormedSpace.exp A) := by
  refine supported_limit (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A) (fun s => ?_)
  exact onSites_sum _ fun n _ => (supported_pow ha n).smul _

theorem supported_rotation (ha : OnSites S A) : OnSites S (propagator A 1) := by
  rw [propagator, one_smul]
  exact supported_exp (ha.smul _)

theorem supported_orbit (ha : OnSites S A) (hb : OnSites S B) : OnSites S (orbit A B 1) :=
  ((supported_rotation ha).mul hb).mul (supported_adjoint (supported_rotation ha))

end Mbl.Localization.Heavy
