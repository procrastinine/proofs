import Kpz.ThermalRegister.CutLift
import Kpz.YangianEnergy.SawCost

/-!
# Changing register coordinates at a thermal cut

Relabelling a register transports the whole train, including its end
couplings. At every finite volume it preserves the cut expectation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable (e : α ≃ γ) {ι : Type} [Fintype ι] [DecidableEq ι]

def relabel (e : α ≃ γ) : Matrix (α × ι) (α × ι) ℂ ≃ₐ[ℂ] Matrix (γ × ι) (γ × ι) ℂ :=
  reindexAlgEquiv ℂ ℂ (Equiv.prodCongr e (Equiv.refl ι))

lemma relabel_apply (X : Matrix (α × ι) (α × ι) ℂ) (i j : γ) (x y : ι) :
    relabel e X (i,x) (j,y) = X (e.symm i,x) (e.symm j,y) := rfl

lemma relabel_star (X : Matrix (α × ι) (α × ι) ℂ) :
    relabel e Xᴴ = (relabel e X)ᴴ := (conjTranspose_reindex ..).symm

lemma relabel_norm (X : Matrix (α × ι) (α × ι) ℂ) :
    ‖relabel e X‖ = ‖X‖ := Cells.reindex_norm _ _

lemma relabel_site (X : Matrix ι ι ℂ) : relabel e (siteHom α _ X) = siteHom γ _ X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [relabel_apply,siteHom_apply,kronecker_apply,Matrix.one_apply,e.symm.injective.eq_iff]

def slotChange (e : α ≃ γ) : Laurent.Emb α γ :=
  { (reindexAlgEquiv ℂ ℂ e).toAlgHom with map_star' := fun _ =>
      (conjTranspose_reindex ..).symm }

lemma relabel_extend (X : Matrix (α × ι) (α × ι) ℂ) :
    relabel e X = Laurent.extendStar ι (slotChange e) X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

lemma relabel_gibbs [Nonempty α] [Nonempty γ] [Nonempty ι]
    (H X : Matrix (α × ι) (α × ι) ℂ) (β : ℝ) :
    gibbs (relabel e H) β (relabel e X) = gibbs H β X :=
  gibbs_hom (relabel e).toAlgHom _ _ _

lemma relabel_turn (U X : Matrix (α × ι) (α × ι) ℂ) :
    relabel e (turnBy U X) = turnBy (relabel e U) (relabel e X) := by
  rw [turnBy,turnBy,map_mul,map_mul,relabel_star]

abbrev changeGate (e : α ≃ γ) (R : Gate α d) := liftGate (slotChange e) R

lemma relabel_vertex (R : Gate α d) (i : Fin n) :
    (changeGate e R).Rg i = relabel e (R.Rg i) := by
  rw [relabel_extend,lift_vertex]

lemma relabel_row (R : Gate α d) (J : List (Fin n)) :
    (changeGate e R).Ul J = relabel e (R.Ul J) := by
  rw [relabel_extend,lift_row]

lemma relabel_full (R : Gate α d) :
    (changeGate e R).Ug (r:=n) = relabel e R.Ug := relabel_row e R (lI n)

lemma relabel_head [NeZero d] [Nonempty α] [Nonempty γ] (R : Gate α d) (k : ℕ) :
    (changeGate e R).Uk (r:=n) k = relabel e (R.Uk k) := by
  rw [relabel_extend,lift_head]

lemma relabel_tail (R : Gate α d) (k : ℕ) :
    (tailRow (changeGate e R) k : Joint γ d n) = relabel e (tailRow R k) := by
  rw [relabel_extend,lift_tail]

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (e : α ≃ γ)

def change (T : Train η R) (e : α ≃ γ) : Train η (changeGate e R) := T.lift (slotChange e)

lemma change_cut [Nonempty α] [Nonempty γ] (n k : ℕ) :
    (T.change e).cut n k = relabel e (T.cut n k) := by
  rw [change,relabel_extend,lift_cut]

lemma change_expect [Nonempty α] [Nonempty γ] (k : ℕ) (β : ℝ) (A : Joint α d (n+1)) :
    gibbs ((T.change e).cut n k) β (relabel e A) = gibbs (T.cut n k) β A := by
  rw [change_cut,relabel_gibbs]

end Train
end Kpz.ThermalTransport
