module

public import Mbl.LateTime.Invariant
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A permutation with one cycle in each sector

Cyclic ordering is only a choice of coordinates. Invariance of an
integer coefficient array under these rotations forces equality of
the coefficients throughout each sector, even for singleton sectors.
-/

@[expose] public section
noncomputable section

open Equiv

namespace Mbl.LateTime

private lemma rotation_constant {n : ℕ} (f : Fin n → ℤ) (h : ∀ i, f (finRotate n i) = f i)
    (i j : Fin n) : f i = f j := by
  have hn := i.neZero
  have hh (k : ℕ) : f ((finRotate n)^[k] i) = f i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ', Function.comp_apply, h, ih]
  have ha := hh (j-i).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at ha
  exact ha.symm

private lemma full_cycle (α : Type*) [Fintype α] :
    ∃ p : Perm α, ∀ f : α → ℤ, (∀ i, f (p i) = f i) → ∀ i j, f i = f j := by
  let e := Fintype.equivFin α
  let p := e.trans ((finRotate _).trans e.symm)
  refine ⟨p, fun f hf i j => ?_⟩
  have hh (a) : (f ∘ e.symm) (finRotate _ a) = (f ∘ e.symm) a := by
    simpa only [p, Equiv.trans_apply, Equiv.apply_symm_apply, Function.comp_apply] using!
      hf (e.symm a)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using!
    rotation_constant _ hh (e i) (e j)

theorem sector_cycle {ι κ : Type*} [Fintype ι] (s : ι → κ) :
    ∃ p : Perm ι, (∀ i, s (p i) = s i) ∧
      ∀ c : ι → ℤ, (∀ i, c (p i) = c i) → ∀ i j, s i = s j → c i = c j := by
  classical
  choose q hq using fun k => full_cycle {i // s i = k}
  let e := sigmaFiberEquiv s
  let p := e.symm.trans ((sigmaCongrRight q).trans e)
  have hp (k : κ) (a : {i // s i = k}) : p a.val = (q k a).val := by
    change p (e ⟨k,a⟩) = _
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨p, fun i => ?_, fun c hc i j hij => ?_⟩
  · exact (congrArg s (hp (s i) ⟨i,rfl⟩)).trans (q (s i) ⟨i,rfl⟩).property
  have he (a : {v // s v = s i}) : c (q _ a).val = c a.val := by
    rw [← hp, hc]
  exact hq (s i) (fun a => c a.val) he ⟨i,rfl⟩ ⟨j,hij.symm⟩

end Mbl.LateTime
