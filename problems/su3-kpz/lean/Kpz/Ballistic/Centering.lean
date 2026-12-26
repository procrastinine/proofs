import Kpz.Ballistic.Cocycle
import Kpz.Ballistic.Forcing
import Kpz.Ballistic.Sector

/-!
# Centering the observable of a pass

The mean per site and a bounded change at the two ends can both be
computed from the expectation of one block. The corrected observable
still adds under concatenation of intervals.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite
open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {D : ∀ n, Joint α d n}
    (η : Bond d) (β : ℝ) (S : Scale (Z η β))


lemma Additive.single_le (h : Additive R D) (j : ℕ) :
    ‖single η β D j‖ ≤ (↑(j+1:ℕ):ℝ) * ‖D 1‖ :=
  (contract_norm (state_positive _ _ _) (state_normalized _ _ _) _).trans (h.linear _)

def Centered (D : ∀ n, Joint α d n) : Prop :=
  HasSum (fun j => ((law η β S).w j:ℂ) • single η β D j) 0

lemma Additive.center (h : Additive R D) (hR : Admits η β R D) :
    ∃ z Y, Centered η β S (corrected R D z Y) := by
  obtain ⟨U,h1,ht,hd,hc⟩ := hR
  let T (j : ℕ) : Module.End ℂ U := (step η β R j).restrict (ht j)
  let Y (j : ℕ) : U := ⟨single η β D j,hd j⟩
  let e : U := ⟨1,h1⟩
  have hf : ∀ x, T 0 x = x → ∃ z : ℂ, x = z • e := by
    intro x hx
    obtain ⟨z,hz⟩ := hc x x.2 (step_commutes η β R x (congrArg Subtype.val hx))
    exact ⟨z,Subtype.ext hz⟩
  have hy := Renewal.mean_summable (law η β S) (Y:=Y) (C:=‖D 1‖) (h.single_le η β)
  obtain ⟨z,y,hz⟩ := Poisson.center (law η β S) T (fun j x => step_norm η β R j x)
    (e:=e) (fun j => Subtype.ext (step_one η β R j)) hf Y hy
  have hm := hz.mapL U.subtypeL
  rw [map_zero] at hm
  refine ⟨z,y,hm.congr_fun fun j => ?_⟩
  change _ = ((law η β S).w j:ℂ) • (single η β D j - (↑(j+1:ℕ):ℂ) • z •
    (1 : Matrix α α ℂ) + (step η β R j y - ↑y))

  have hu : contract (state η β j) (1 : Joint α d (j+1)) = 1 := by
    rw [← map_one (auxHom α _),contract_aux,state_normalized,one_smul]
  simp only [single,corrected,step_apply,map_add,map_sub,map_smul,hu,contract_aux,
    state_normalized,one_smul]

lemma Additive.mean_step (h : Additive R D) (n : ℕ) :
    total η β S D (n+1) =
      (∑ j ∈ range (n+1), ((law η β S).w j:ℂ) •
        ((law η β S).u (n-j):ℂ) • single η β D j) +
      ∑ j ∈ range (n+1), ((law η β S).w j:ℂ) • step η β R j (total η β S D (n-j)) := by
  rw [first,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h.2,map_add,contract_front _ _ _ (freeState_normalized _ _ _),contract_extend,
    total,map_smul,step_apply,smul_add,smul_add]
  rfl

end Kpz.Ballistic
