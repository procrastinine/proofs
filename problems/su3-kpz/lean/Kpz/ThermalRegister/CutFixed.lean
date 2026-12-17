import Kpz.ThermalRegister.CutSwap

/-!
# Endpoint operators independent of the interval

A train with fixed endpoint matrices retains this property under
composition and arbitrary embeddings of its register algebra.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

open Laurent

variable [NeZero d] {η : Bond d} {T : Train η R} {W : Train η S}

def FixedEnds (T : Train η R) : Prop :=
  ∃ X : Bool → PairM α (Fin d), ∀ n b, T.C n b = thA (endSite b n) (X b)

lemma FixedEnds.lift (h : T.FixedEnds) (f : Emb α γ) : (T.lift f).FixedEnds := by
  obtain ⟨X,hX⟩ := h
  refine ⟨fun b => extendStar _ f (X b),fun n b => ?_⟩
  change extendStar _ f (T.C n b) = _
  rw [hX]
  exact Profile.Cut.extend_thA f.toAlgHom _ _

lemma FixedEnds.change (h : T.FixedEnds) (e : α ≃ γ) : (T.change e).FixedEnds :=
  h.lift (slotChange e)

lemma fixed_unit (η : Bond d) : (unit η).FixedEnds :=
  ⟨fun _ => 0,fun _ _ => (map_zero _).symm⟩

variable [Nonempty α] [Nonempty γ]

lemma FixedEnds.combine (h : T.FixedEnds) (h' : W.FixedEnds) : (T.combine W).FixedEnds := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := h'
  let a := gA γ R.R
  let b := gB α S.R
  refine ⟨fun e => if e then b * gA γ (X true) * bᴴ + gB α (Y true)
    else gA γ (X false) + aᴴ * gB α (Y false) * a,fun n e => ?_⟩
  unfold Train.combine
  cases e <;> simp only [a,b,hX,hY,Gate.Rg,Bool.false_eq_true,ite_false,ite_true,
    map_add,map_mul,thA_conjTranspose,thA_gA,thA_gB]

lemma FixedEnds.append (h : T.FixedEnds) (h' : W.FixedEnds) : (T.append W).FixedEnds :=
  (h'.combine h).change _

end Train
end Kpz.ThermalTransport
