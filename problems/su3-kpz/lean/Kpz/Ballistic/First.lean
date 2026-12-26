import Kpz.ThermalState.BlockFinite
import Kpz.ThermalState.BlockTilt
import Kpz.ThermalCurrent.Compose

/-!
# Conditioning a matrix expectation on the first renewal block

We leave the auxiliary spin untraced. Each coefficient then satisfies
the same first-block decomposition, with the remaining sites in the
free state of a shorter interval.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (S : Scale (Z η β))
    {E : Type} [AddCommGroup E] [Module ℝ E]

open Kpz.Rows.Finite

private lemma weighted (F : ∀ n, Obs d n →ₗ[ℝ] E) (n : ℕ) :
    (law η β S).u n • F n (freeState η β n) =
    ∑ js ∈ pieces n, (law η β S).product js •
      F (chain η β js).len (chain η β js).mat := by
  have ht {m} (P : Segment d) (h : P.len = m) : F m (P.atLength m) = F P.len P.mat := by
    subst m; simp [Segment.atLength]
  rw [free_pieces η β S,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun js hjs => ?_
  rw [map_smul,ht _ (chain_length_of_mem η β hjs),smul_smul,Law.conditioned,
    mul_div_cancel₀ _ ((law η β S).upos _).ne']

private def prepend (F : ∀ n, Obs d n →ₗ[ℝ] E) {m : ℕ} (D : Obs d m)
    (n : ℕ) : Obs d n →ₗ[ℝ] E where
  toFun P := F (m+n) (tensor D P)
  map_add' _ _ := by simp only [tensor,map_add,Matrix.mul_add]
  map_smul' _ _ := by
    rw [RingHom.id_apply,tensor,tensor,← Complex.coe_smul,map_smul,
      Complex.coe_smul,Matrix.mul_smul,map_smul]

theorem first_block (F : ∀ n, Obs d n →ₗ[ℝ] E) (n : ℕ) :
    (law η β S).u (n+1) • F (n+1) (freeState η β (n+1)) =
    ∑ j ∈ range (n+1), (law η β S).w j • ((law η β S).u (n-j) •
      F (j+1+(n-j)) (tensor (state η β j) (freeState η β (n-j)))) := by
  rw [weighted η β S F,sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  change _ = (law η β S).w j • ((law η β S).u (n-j) •
    prepend F (state η β j) (n-j) (freeState η β (n-j)))
  rw [weighted η β S,Finset.smul_sum]
  exact sum_congr rfl fun js _ => by rw [Law.product_cons,smul_smul]; rfl

variable {α : Type} [Fintype α] [DecidableEq α]

def total (D : ∀ n, Joint α d n) (n : ℕ) : Matrix α α ℂ :=
  ((law η β S).u n:ℂ) • contract (freeState η β n) (D n)

lemma first (D : ∀ n, Joint α d n) (n : ℕ) :
    total η β S D (n+1) =
      ∑ j ∈ range (n+1), ((law η β S).w j:ℂ) • (((law η β S).u (n-j):ℂ) •
        contract (tensor (state η β j) (freeState η β (n-j))) (D (j+1+(n-j)))) := by
  simp only [total,Complex.coe_smul]
  exact first_block η β S (fun m => (contract.flip (D m)).restrictScalars ℝ) n

end Kpz.Ballistic
