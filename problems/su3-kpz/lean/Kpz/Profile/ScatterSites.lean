import Kpz.Profile.ScatterFlatten
import Kpz.Profile.ScatterExtension

/-!
# Independent registers and distinct physical sites

A matrix with auxiliary entries can be flattened into the ordinary
tensor product. Inserting it at a physical site leaves the auxiliary
operators unchanged. This gives the commutation relations needed when
a pair of monodromy matrices is regrouped by physical site.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {d r : ℕ} [NeZero d]

lemma Intertwines.flatten_eq {U : Matrix ι ι ℂ} {A B : Matrix κ κ (Matrix ι ι ℂ)}
    (h : Intertwines U A B) :
    auxHom ι κ U * flatten A = flatten B * auxHom ι κ U := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change blkM (auxHom ι κ U * flatten A) i j a b = blkM (flatten B * auxHom ι κ U) i j a b
  rw [auxHom_apply, blkM_kron_mul, blkM_mul_kron, flatten_block, flatten_block, h]

lemma thA_commuting {A B : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    (h : ∀ i j k l, Commute (A i j) (B k l)) {p q : Fin r} (hpq : p ≠ q) :
    Commute (thA p (flatten A)) (thA q (flatten B)) := by
  simp only [flatten_expansion, map_sum, map_mul, thA_aux, thA_site]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  refine Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => ?_
  refine Commute.mul_left (Commute.mul_right ((h i j k l).map _) (aux_site_comm _ _))
    (Commute.mul_right (aux_site_comm _ _).symm ?_)
  exact Commute.map (loc_comm hpq _ _) _

lemma thA_commuting_aux {A : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    {B : Matrix ι ι ℂ} (h : ∀ i j, Commute (A i j) B) (p : Fin r) :
    Commute (thA p (flatten A)) (auxHom ι (Cfg d r) B) := by
  have he : Intertwines B A A := fun i j => (h i j).symm.eq
  have g := congrArg (thA p) he.flatten_eq
  rw [map_mul, map_mul, thA_aux] at g
  exact g.symm

lemma local_commute {α : Type} [Fintype α] [DecidableEq α] (I : α → Type)
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {i j : α} (h : i ≠ j) (A : Matrix (I i) (I i) ℂ) (B : Matrix (I j) (I j) ℂ) :
    Commute (localFactor I i A) (localFactor I j B) := by
  rw [← pairHom_left I h, ← pairHom_right I h]
  exact Commute.map (aux_site_comm A B) _

end Kpz.Profile.Scatter
