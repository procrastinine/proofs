import Kpz.Fluctuation.SharedSite
import Kpz.Rows.GateColumn

/-!
# Attaching a site to a register and a finite interval

The identification preserves the normalized trace. It sends the
new gate to the last site and leaves the old sweep on the prefix.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile Kpz.Profile.Scatter Kpz.Rows.Finite

variable {n : ℕ}

def snocEquiv (α : Type) (d n : ℕ) :
    α × Cfg d (n+1) ≃ (α × Cfg d n) × Fin d :=
  (eXg α (R:=n) (k:=1) (d:=d)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin d)))

omit [Nonempty α] in
lemma snocEquiv_apply (a : α) (x : Cfg d (n+1)) :
    snocEquiv α d n (a,x) = ((a,fun i => x i.castSucc),x (Fin.last n)) := by
  rw [snocEquiv,Equiv.trans_apply,eXg_apply]
  rfl

def attach (α : Type) [Fintype α] [DecidableEq α] (d n : ℕ) :
    Pair (α × Cfg d n) d ≃ₐ[ℂ] Mat (α × Cfg d (n+1)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (snocEquiv α d n).symm

omit [Nonempty α] in
lemma attach_apply (X : Pair (α × Cfg d n) d) (a b : α) (x y : Cfg d (n+1)) :
    attach α d n X (a,x) (b,y) = X ((a,fun i => x i.castSucc),x (Fin.last n))
      ((b,fun i => y i.castSucc),y (Fin.last n)) := by
  change X (snocEquiv α d n (a,x)) (snocEquiv α d n (b,y)) = _
  rw [snocEquiv_apply,snocEquiv_apply]

omit [Nonempty α] [NeZero d] in
lemma attach_adj (X : Pair (α × Cfg d n) d) :
    (attach α d n X)ᴴ = attach α d n Xᴴ := rfl

lemma ms_attach (X : Pair (α × Cfg d n) d) :
    ms (attach α d n X) = ms X := by
  rw [ms,attach_adj,← map_mul]
  exact congrArg Complex.re (ntr_embedding (attach α d n).toLinearMap
    (map_one (attach α d n)) (map_mul (attach α d n)) _)

omit [Nonempty α] in
lemma attach_old (X : Mat (α × Cfg d n)) :
    attach α d n (auxHom _ _ X) = xE α 1 X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [attach_apply,xE,embA_apply,eXg_apply,eXg_apply]
  simp only [auxHom_apply,kronecker_apply,Matrix.one_apply]
  have he : (fun i : Fin 1 => x (Fin.natAdd n i)) = (fun i => y (Fin.natAdd n i)) ↔
      x (Fin.last n) = y (Fin.last n) := by
    exact ⟨fun h => congrFun h 0,fun h => funext fun i => by fin_cases i; exact h⟩
  exact congrArg (fun c : ℂ => X (a,fun i => x i.castSucc) (b,fun i => y i.castSucc) * c)
    (if_congr he.symm rfl rfl)

omit [Nonempty α] in
lemma attach_new (X : Pair α d) :
    attach α d n (Cut.extend (Fin d) (auxHom α (Cfg d n)) X) = thA (Fin.last n) X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [attach_apply,Cut.extend_entry,auxHom_apply,kronecker_apply,Matrix.one_apply,
    thA_apply,thF]
  have he : (fun i : Fin n => x i.castSucc) = (fun i => y i.castSucc) ↔
      y = Function.update x (Fin.last n) (y (Fin.last n)) := by
    constructor
    · intro h
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
        exact (congrFun h j).symm
    · intro h
      funext i
      have ht := congrFun h i.castSucc
      rw [Function.update_of_ne (Fin.castSucc_ne_last i)] at ht
      exact ht.symm
  rw [mul_ite,mul_one,mul_zero]
  exact if_congr he rfl rfl

end Kpz.Fluctuation
