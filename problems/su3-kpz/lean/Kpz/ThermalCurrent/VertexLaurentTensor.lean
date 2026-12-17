import Kpz.ThermalCurrent.VertexLaurentPanel

/-!
# Tensor identities for register operations in arbitrary slots

The intertwining equations involve at most three labels. They hold
inside a common ambient representation because each leg is sent to
the prescribed matrix representation on that slot.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}


variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma insertPair_eq (f : Emb α γ) (g : Emb β γ) (Z : Emb (α × β) γ)
    (hf : ∀ X, Z (auxHom α β X) = f X) (hg : ∀ Y, Z (siteHom α β Y) = g Y)
    (M : PairM α β) : insertPair f g M = Z M := by
  conv_rhs => rw [kron_decomp M]
  simp only [insertPair,map_sum,map_smul,map_mul,hf,hg]

lemma insertPair_commutes (f : Emb α γ) (g : Emb β γ) (M : PairM α β) (Y : Mat γ)
    (hf : ∀ X, Commute (f X) Y) (hg : ∀ X, Commute (g X) Y) :
    Commute (insertPair f g M) Y := by
  rw [insertPair]
  repeat' refine Commute.sum_left _ _ _ fun _ _ => ?_
  exact ((hf _).mul_left (hg _)).smul_left _

lemma extendStar_left (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    (A : PairM α δ) :
    extendStar δ (productStar f g hc) (Mixed.left α β δ A) = extendStar δ f A := by
  apply blkM_ext
  intro i j
  rw [extendStar_entry,extendStar_entry]
  exact productStar_aux f g hc (blkM A i j)

lemma extendStar_right (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    (A : PairM β δ) :
    extendStar δ (productStar f g hc) (Mixed.right α β δ A) = extendStar δ g A := by
  apply blkM_ext
  intro i j
  rw [extendStar_entry,extendStar_entry]
  exact productStar_site f g hc (blkM A i j)

lemma extendStar_commutes (f : Emb α γ) (U : PairM α δ) (X : Mat γ)
    (h : ∀ Y, Commute (f Y) X) : Commute (extendStar δ f U) (auxHom γ δ X) := by
  apply Mixed.ext_entry
  intro i j
  rw [entry_mul_aux,entry_aux_mul]
  exact (h (blkM U i j)).eq

lemma Swaps.ambient {M : PairM α β} {U : PairM α δ} {W : PairM β δ}
    (e : Swaps M U W) (f : Emb α γ) (g : Emb β γ)
    (hc : ∀ X Y, Commute (f X) (g Y)) :
    auxHom γ δ (insertPair f g M) * (extendStar δ f U * extendStar δ g W) =
      extendStar δ g W * extendStar δ f U * auxHom γ δ (insertPair f g M) := by
  have he := congrArg (extendStar δ (productStar f g hc)) e
  simpa only [map_mul,firstTwo,extendStar_left,extendStar_right,extendStar_aux,productStar_apply]
    using he

lemma extendStar_physical (f : Emb α γ) (M : PairM α β) :
    insertPair ((auxStar γ β).comp f) (siteStar γ β) M = extendStar β f M :=
  insertPair_eq _ _ _ (extendStar_aux β f) (extendStar_site f) M

lemma triple_embedding (f : Emb α κ) (g : Emb β κ) (k : Emb γ κ)
    (hfg : ∀ X Y, Commute (f X) (g Y)) (hfk : ∀ X Y, Commute (f X) (k Y))
    (hgk : ∀ X Y, Commute (g X) (k Y)) :
    ∃ Z : Emb ((α × β) × γ) κ,
      (∀ M, Z (firstTwo α β γ M) = insertPair f g M) ∧
      (∀ N, Z (Mixed.left α β γ N) = insertPair f k N) ∧
      (∀ L, Z (Mixed.right α β γ L) = insertPair g k L) := by
  let p := productStar f g hfg
  have hp : ∀ X Y, Commute (p X) (k Y) := by
    intro X Y
    rw [show p X = insertPair f g X from productStar_apply _ _ _ X]
    exact insertPair_commutes _ _ _ _ (fun Z => hfk Z Y) (fun Z => hgk Z Y)
  let Z := productStar p k hp
  refine ⟨Z,fun M => ?_,fun N => ?_,fun L => ?_⟩
  · exact (productStar_aux p k hp M).trans (productStar_apply f g hfg M)
  · refine (insertPair_eq f k (Z.comp (extendStar γ (auxStar α β))) ?_ ?_ N).symm
    · intro X
      rw [StarAlgHom.comp_apply,extendStar_aux]
      exact (productStar_aux p k hp _).trans (productStar_aux f g hfg X)
    intro X
    rw [StarAlgHom.comp_apply,extendStar_site]
    exact productStar_site p k hp X
  refine (insertPair_eq g k (Z.comp (extendStar γ (siteStar α β))) ?_ ?_ L).symm
  · intro X
    rw [StarAlgHom.comp_apply,extendStar_aux]
    exact (productStar_aux p k hp _).trans (productStar_site f g hfg X)
  intro X
  rw [StarAlgHom.comp_apply,extendStar_site]
  exact productStar_site p k hp X

end Laurent
end Kpz.ThermalCurrent
