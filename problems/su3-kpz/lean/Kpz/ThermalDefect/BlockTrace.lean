import Kpz.ThermalDefect.TraceTest

/-!
# Testing only diagonal spectator blocks

Each output block satisfies the same register intertwining identities
as the inputs. Thus a rule for traces of register matrices applies to
continuous tests with an arbitrary spectator.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}


variable {E B : Type} [Fintype E] [DecidableEq E] {p : ℝ}


def subentry (X : PairM ι E) (x y : E) :=
  X.submatrix (fun a => (a,x)) (fun b => (b,y))

omit [DecidableEq ι] [DecidableEq κ] in
theorem Wire.subentry {X : PairM ι E} {Y : PairM κ E} {i : Matrix ι κ ℂ}
    (h : Wire i X Y) (x y : E) :
    subentry X x y * i = i * subentry Y x y := by
  ext a b
  exact (Wire.entry_iff.mp h) a b x y

omit [DecidableEq ι] [DecidableEq E] in
theorem ntr_subentry (X : PairM ι E) :
    ntr X = (Fintype.card E:ℂ)⁻¹ * ∑ x, ntr (subentry X x x) := by
  simp only [ntr,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,
    Matrix.trace,Fintype.sum_prod_type,Matrix.diag_apply,subentry,Matrix.submatrix_apply]
  rw [Finset.sum_comm, ← Finset.mul_sum, mul_assoc]

variable {A : B → Term ι d} {D : B → Term κ d} {H : B → Term μ d}

omit [NeZero d] in
theorem TraceSplit.of_blocks
    {K : Matrix ι κ ℂ → Prop} {L : Matrix ι μ ℂ → Prop}
    (hk : ∀ i, K i → ∀ b, Wire i (A b) (D b))
    (hl : ∀ j, L j → ∀ b, Wire j (A b) (H b))
    (ht : ∀ X : Mat ι, ∀ Y : Mat κ, ∀ Z : Mat μ,
      (∀ i, K i → X * i = i * Y) → (∀ j, L j → X * j = j * Z) →
        ntr X = p * ntr Y + (1-(p:ℂ)) * ntr Z) :
    TraceSplit A D H p := by
  intro E _ _ T
  have he (x : E) := ht (subentry (T.eval A) x x)
    (subentry (T.eval D) x x) (subentry (T.eval H) x x)
    (fun i hi => (T.natural (hk i hi)).subentry x x)
    (fun j hj => (T.natural (hl j hj)).subentry x x)
  rw [ntr_subentry,ntr_subentry (T.eval D),ntr_subentry (T.eval H)]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end Kpz.ThermalDefect
