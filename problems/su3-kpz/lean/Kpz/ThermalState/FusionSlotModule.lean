import Kpz.ThermalState.FusionPathLine
import Kpz.Profile.ScatterHighestSpace

/-!
# The diagonal action on the space selected by a rectangular path
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ} {ψ : Cfg d n → ℂ}

def relabel (σ : Perm (Fin n)) : (Cfg d n → ℂ) →ₗ[ℂ] (Cfg d n → ℂ) where
  toFun ψ w := ψ (w ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma relabel_apply (σ : Perm (Fin n)) (ψ : Cfg d n → ℂ) (w : Cfg d n) :
    relabel σ ψ w = ψ (w ∘ σ) := rfl

lemma relabel_mul (σ τ : Perm (Fin n)) (ψ : Cfg d n → ℂ) :
    relabel (σ * τ) ψ = relabel σ (relabel τ ψ) := rfl

lemma relabel_unit (σ : Perm (Fin n)) (ψ : Cfg d n → ℂ) (a c : Fin d) :
    Gfull d n a c *ᵥ relabel σ ψ = relabel σ (Gfull d n a c *ᵥ ψ) := by
  funext w
  rw [relabel_apply (ψ:=Gfull d n a c *ᵥ ψ),matrix_unit,matrix_unit]
  refine sum_bij' (fun p _ => σ.symm p) (fun q _ => σ q) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa [mem_fibre] using hp
  · intro q hq
    simpa [mem_fibre] using hq
  · exact fun _ _ => σ.apply_symm_apply _
  · exact fun _ _ => σ.symm_apply_apply _
  · intro p _
    rw [relabel_apply,Function.update_comp_equiv]

def slotSpin (d n : ℕ) : Matrix (Fin d) (Fin d) (Matrix (Cfg d n) (Cfg d n) ℂ) :=
  fun i j => Gfull d n j i

lemma slotSpin_herm (d n : ℕ) : (slotSpin d n)ᴴ = slotSpin d n := by
  ext i j : 1
  exact Gfull_star d n i j

lemma slotSpin_brackets (d n : ℕ) : Brackets (slotSpin d n) (slotSpin d n) :=
  fun i j k l => Gfull_comm d n j i l k

def paths (d b m : ℕ) : Submodule ℂ (Cfg d (b*m) → ℂ) where
  carrier := {ψ | OnPath ψ}
  zero_mem' p := by
    change (∑ q ∈ Iio p, relabel (swap p q) (0 : Cfg d (b*m) → ℂ)) =
      (content p : ℂ) • 0
    simp
  add_mem' {x y} hx hy p := by
    change (∑ q ∈ Iio p, relabel (swap p q) (x+y)) = (content p : ℂ) • (x+y)
    simp only [map_add,Finset.sum_add_distrib,smul_add]
    exact congrArg₂ (· + ·) (hx p) (hy p)
  smul_mem' r x hx p := by
    change (∑ q ∈ Iio p, relabel (swap p q) (r • x)) = (content p : ℂ) • r • x
    simp only [map_smul,← Finset.smul_sum]
    rw [smul_comm (content p : ℂ) r]
    exact congrArg (r • ·) (hx p)

lemma paths_stable (d b m : ℕ) : Stable (paths d b m) (slotSpin d (b*m)) := by
  intro i j v hv p
  change (∑ q ∈ Iio p, relabel (swap p q) (Gfull d (b*m) j i *ᵥ v)) =
    (content p : ℂ) • Gfull d (b*m) j i *ᵥ v
  simp only [← relabel_unit,← Matrix.mulVec_sum,← Matrix.mulVec_smul]
  exact congrArg (Gfull d (b*m) j i *ᵥ ·) (hv p)

end Kpz.ThermalState.Fusion
