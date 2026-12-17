import Kpz.ThermalCurrent.VertexQuadraticPrefix
import Kpz.ThermalState.BlockFreshRight

/-!
# Decomposition at the last renewal

The output of a joint test on a free interval can be averaged by
splitting off its final block. This operation reverses the order of
the independent lengths only. It requires no reflection symmetry of
the block matrices.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

open Segment

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β))

private lemma weighted (F : ∀ n, Obs d n →ₗ[ℝ] ℝ) (n : ℕ) :
    (law η β S).u n * F n (freeState η β n) =
      ∑ js ∈ pieces n, (law η β S).product js *
        F (chain η β js).len (chain η β js).mat := by
  rw [free_pieces_apply η β S,Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [Law.conditioned,← mul_assoc,
    mul_div_cancel₀ _ ((law η β S).upos _).ne']

private def appendTest (F : ∀ n, Obs d n →ₗ[ℝ] ℝ)
    (D : Obs d n) (m : ℕ) : Obs d m →ₗ[ℝ] ℝ where
  toFun P := F (m+n) (tensor P D)
  map_add' _ _ := by simp only [tensor,map_add,Matrix.add_mul]
  map_smul' _ _ := by
    rw [RingHom.id_apply,tensor,tensor,← Complex.coe_smul,map_smul,Complex.coe_smul,Matrix.smul_mul,map_smul]

/-- An identity of unnormalized expectations for arbitrary linear tests. -/
theorem last_block (F : ∀ n, Obs d n →ₗ[ℝ] ℝ) (n : ℕ) :
    (law η β S).u (n+1) * F (n+1) (freeState η β (n+1)) =
      ∑ j ∈ range (n+1), (law η β S).w j *
        ((law η β S).u (n-j) *
          F (n-j+(j+1)) (tensor (freeState η β (n-j)) (state η β j))) := by
  rw [weighted η β S F,← sum_reverse_pieces,sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  change _ = (law η β S).w j * ((law η β S).u (n-j) *
    appendTest F (state η β j) (n-j) (freeState η β (n-j)))
  rw [weighted η β S,← sum_reverse_pieces,Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [Law.product_reverse,Law.product_cons,Law.product_reverse,List.reverse_cons,List.reverse_reverse,
    chain_append,chain,chain,join_empty,mul_assoc]
  rfl

open Kpz.Rows.Finite

def functional (M : Joint α d n) : Obs d n →ₗ[ℝ] ℝ where
  toFun A := (ntr (A * ptrA M)).re
  map_add' _ _ := by rw [Matrix.add_mul,ntr_add,Complex.add_re]
  map_smul' x A := by
    rw [RingHom.id_apply,smul_eq_mul,← Complex.coe_smul,Matrix.smul_mul,ntr_smul,
      Complex.re_ofReal_mul]

omit [NeZero d] in
theorem functional_apply (M : Joint α d n) (A : Obs d n) :
    functional M A = (ntr (contract A M)).re := by rw [contract_ntr]; rfl

def evaluate (D X : Mat α) := (ntr (D * X)).re

def inserted (η : Bond d) (β : ℝ) (R : Gate α d) (E : Bool → PairM α (Fin d))
    (X : Mat α) (n : ℕ) : Obs d n →ₗ[ℝ] ℝ :=
  functional (cocycle η β E false n * registerSweep R X n)

def lastValue (η : Bond d) (β : ℝ) (R : Gate α d) (E : Bool → PairM α (Fin d))
    (X : Mat α) (j n : ℕ) :=
  inserted η β R E X (n+(j+1)) (tensor (freeState η β n) (state η β j))

namespace Ends

variable {η} (h : Ends η R T V L ε a E)
include h

theorem last_sum (S : Scale (Z η β)) (X : Mat α) (n : ℕ) :
    (law η β S).u (n+1) * evaluate (density η β E (n+1)) X =
      ∑ j ∈ range (n+1), (law η β S).w j *
        ((law η β S).u (n-j) * lastValue η β R E X j (n-j)) := by
  rw [evaluate,h.exit]
  have hl := last_block η β S (inserted η β R E X) n
  rwa [inserted,functional_apply] at hl

end Ends
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
