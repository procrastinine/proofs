import Kpz.YangianCorrected.RegisterSlots
import Kpz.ThermalState.FusionPath

/-!
# Projection onto symmetric doublet tensors

In each physical matrix row, invariance under adjacent swaps is
equivalent to membership of every corresponding column in the
symmetric register space.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

def projection (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :=
  siteHom α (Cfg 2 s) (symJ 2 s * (symJ 2 s)ᴴ)

lemma projection_star : star (projection α s) = projection α s := by
  rw [projection,star_siteHom,conjTranspose_mul,conjTranspose_conjTranspose]

lemma symmetric_entry (σ : Equiv.Perm (Fin s)) (x : Cfg 2 s) (i : SymIdx 2 s) :
    symJ 2 s (x ∘ σ) i = symJ 2 s x i := (symBasis 2 s i).property σ x

lemma perm_projection (σ : Equiv.Perm (Fin s)) :
    slotPerm α 2 s σ * projection α s = projection α s ∧
    projection α s * slotPerm α 2 s σ = projection α s := by
  constructor
  · ext ⟨a,x⟩ ⟨b,y⟩
    rw [slotPerm_left]
    simp only [projection,siteHom_apply,kronecker_apply,
      Matrix.mul_apply,symmetric_entry]
  · ext ⟨a,x⟩ ⟨b,y⟩
    rw [slotPerm_right]
    simp only [projection,siteHom_apply,kronecker_apply,
      Matrix.mul_apply,conjTranspose_apply,symmetric_entry]

lemma fixed_column {ψ : Cfg 2 s → ℂ}
    (h : ∀ i j : Fin s, i.val+1 = j.val → swapAction i j ψ = ψ) :
    WithLp.toLp 2 ψ ∈ symSub 2 s := by
  have hv := exchange_rows (y:=fun _ : Fin s => (0:Fin 2)) monotone_const
    (ψ:=ψ) (fun i j h' _ => h i j h')
  change ∀ σ : Equiv.Perm (Fin s), ∀ w : Cfg 2 s, ψ (w ∘ σ) = ψ w
  intro σ
  refine σ.swap_induction_on (fun _ => rfl) ?_
  intro τ i j _ ih w
  exact (ih (w ∘ Equiv.swap i j)).trans (hv i j rfl w)

theorem projects (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    (register α s).Projects (projection α s) where
  ends i j h := by
    rw [swap_eq α h]
    exact (perm_projection _).symm
  onto X h := by
    ext ⟨a,x⟩ ⟨b,y⟩
    let ψ := fun w => X (a,w) (b,y)
    have he : WithLp.toLp 2 ψ ∈ symSub 2 s := by
      refine fixed_column fun i j hij => funext fun w => ?_
      have he := h i j hij
      rw [swap_eq α (show i ≠ j by omega)] at he
      exact (slotPerm_left _ _ _ _ _ _).symm.trans
        (congrArg (fun Y => Y (a,w) (b,y)) he)
    have hc := congrFun (symJ_mulVec_conj he) x
    rw [Matrix.mulVec_mulVec] at hc
    rw [projection,siteHom_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single a]
    · simpa [ψ,mulVec,dotProduct] using hc
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

end Kpz.Yangian.Corrected.Symmetric
