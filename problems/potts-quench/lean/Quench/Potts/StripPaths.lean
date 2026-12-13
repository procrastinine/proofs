module

public import Quench.Potts.RingTrace

/-!
# A trace with arbitrary cuts between strips

Every strip contains the same positive number of rows of local
transfers. We allow a different transfer in each row and an arbitrary
matrix connecting the end of each strip to the beginning of the next.
Expanding both products leaves an independent state on each boundary
of every strip.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Strip

open Matrix

variable {X R : Type*} {n k : ℕ}

/-- Assign first state, last state and intermediate states of a strip. -/
def pack (n : ℕ) (X : Type*) :
    (X × X × (Fin n → X)) ≃ (Fin (n+2) → X) :=
  ((Equiv.refl X).prodCongr (Fin.snocEquiv (fun _ : Fin (n+1) => X))).trans
    (Fin.consEquiv (fun _ : Fin (n+2) => X))

theorem first (a : X × X × (Fin n → X)) : pack n X a 0 = a.1 := by
  simp [pack]

theorem last (a : X × X × (Fin n → X)) : pack n X a (Fin.last (n+1)) = a.2.1 := by
  rw [show Fin.last (n+1) = (Fin.last n).succ from rfl]
  simp [pack]

theorem before (a : X × X × (Fin n → X)) (i : Fin (n+1)) :
    pack n X a i.castSucc = @Fin.cons n (fun _ => X) a.1 a.2.2 i := by
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact first a
  | succ i =>
    rw [show i.succ.castSucc = i.castSucc.succ from rfl]
    simp [pack]

theorem after (a : X × X × (Fin n → X)) (i : Fin (n+1)) :
    pack n X a i.succ = @Fin.snoc n (fun _ => X) a.2.2 a.2.1 i := by
  simp [pack]

def join (k n : ℕ) (X : Type*) :
    ((Fin k → X) × (Fin k → X × (Fin n → X))) ≃ (Fin k → Fin (n+2) → X) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => X × (Fin n → X))).symm.trans
    (Equiv.piCongrRight fun _ => pack n X)

variable [Fintype X] [DecidableEq X] [CommSemiring R]

def weight (M : Fin (n+1) → Matrix X X R) (x : Fin (n+2) → X) : R :=
  ∏ i, M i (x i.castSucc) (x i.succ)

theorem block (M : Fin (n+1) → Matrix X X R) (Y : Matrix X X R) (a b : X) :
    (ringProduct M * Y) a b =
      ∑ u : X × (Fin n → X), weight M (pack n X (a,u)) * Y u.1 b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ringProduct_apply, sum_mul, weight, before, after]

theorem trace_strips (hk : 0 < k) (M : Fin k → Fin (n+1) → Matrix X X R)
    (Y : Fin k → Matrix X X R) :
    trace (ringProduct fun i => ringProduct (M i) * Y i) =
      ∑ x : Fin k → Fin (n+2) → X,
        (∏ i, weight (M i) (x i)) *
          ∏ i, Y i (x i (Fin.last (n+1))) (x (finRotate k i) 0) := by
  rw [ringProduct_trace hk, ← Equiv.sum_comp (join k n X), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [block, Fintype.prod_sum, prod_mul_distrib]
  refine sum_congr rfl fun u _ => ?_
  have hj (i : Fin k) : join k n X (a,u) i = pack n X (a i,u i) := rfl
  simp only [hj, first, last]

end Quench.Potts.Strip
