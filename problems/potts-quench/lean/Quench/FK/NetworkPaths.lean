module

public import Quench.FK.Network

/-!
# Two distinct imaginary-time evolutions on a Potts network

The two intervals need not have the same Hamiltonian. Each layer is
assigned its own site fields and edges, and the Gibbs product has a
single spin expansion on the union of the two graphs. This gives
the correlation signs even across a change of couplings.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix Filter Topology NormedSpace

variable {n : ℕ} {J E C : Type*}

namespace Network

abbrev PathEdge (n : ℕ) (J E : Type*) := Fin 2 × Fin (n+1) × (J ⊕ E)

structure Layer (J E : Type*) where
  network : Network J E
  d : ℝ
  pos : 0 < d

def Layer.matrix [Fintype J] [Fintype E] (C : Type*) [Fintype C] [DecidableEq C]
    (L : Layer J E) := L.network.kernel C L.d

variable (P : Fin 2 → Fin (n+1) → Layer J E)

def pathEnds : PathEdge n J E → Vertex 2 n J × Vertex 2 n J
  | (i,l,.inl j) => ((i,l.succ,j),(i,l.castSucc,j))
  | (i,l,.inr e) => ((i,l.succ,((P i l).network.ends e).1),(i,l.succ,((P i l).network.ends e).2))

variable (C : Type*) [Fintype C] [Nonempty C]

def pathOdds : PathEdge n J E → ℝ
  | (i,l,.inl j) => ((P i l).network.jump (P i l).d j)⁻¹
  | (i,l,.inr e) => (P i l).d * ((P i l).network.exchange e * q C)

def pathModel : Model (Vertex 2 n J) (PathEdge n J E) where
  q := q C
  one_le := by unfold q; exact_mod_cast Fintype.card_pos
  ends := pathEnds P
  odds := pathOdds P C
  nonneg := by
    rintro ⟨i,l,j|e⟩
    · exact inv_nonneg.mpr ((P i l).network.jump_pos (P i l).pos j).le
    · exact mul_nonneg (P i l).pos.le
        (mul_nonneg ((P i l).network.exchange_nonneg e) (Nat.cast_nonneg _))

variable {C} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq C]

def pathScale :=
  ∏ i, ∏ l : Fin (n+1), ∏ j, (P i l).network.jump (P i l).d j

omit [DecidableEq J] [Nonempty C] in
theorem path_layer (c : Vertex 2 n J → C) (i : Fin 2) (l : Fin (n+1)) :
    (P i l).network.kernel C (P i l).d (rows 2 n J C c i l.castSucc) (rows 2 n J C c i l.succ) =
      (∏ j, (P i l).network.jump (P i l).d j) *
        ∏ b, (1 + pathOdds P C (i,l,b) *
          δ (c (pathEnds P (i,l,b)).1) (c (pathEnds P (i,l,b)).2)) := by
  rw [Fintype.prod_sum_type, ← mul_assoc, ← prod_mul_distrib]
  unfold kernel
  refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) (prod_congr rfl fun e _ => ?_)
  · dsimp only [pathOdds, pathEnds]
    rw [mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ ((P i l).network.jump_pos (P i l).pos j).ne', one_mul, add_comm]
    rfl
  · simp only [pathOdds, pathEnds, mul_assoc]
    rfl

omit [DecidableEq J] in
theorem path_weights (c : Vertex 2 n J → C) :
    (∏ i, Strip.weight (fun l => (P i l).network.kernel C (P i l).d)
      (rows 2 n J C c i)) =
      pathScale P * (pathModel P C).spinWeight univ c := by
  simp only [Strip.weight, path_layer P, pathScale, Model.spinWeight,
    Fintype.prod_prod_type, prod_mul_distrib]
  rfl

theorem path_represents :
    Represents (ringProduct fun l => (P 0 l).network.kernel C (P 0 l).d)
      (ringProduct fun l => (P 1 l).network.kernel C (P 1 l).d)
      (pathModel P C) ⊥ univ (Mesh.cut n 0) (Mesh.cut n 1) (pathScale P) := by
  intro A B
  have h := Strip.trace_strips (by decide : 0 < 2)
    (fun i l => (P i l).network.kernel C (P i l).d : Fin 2 → Fin (n+1) → Matrix (J → C) (J → C) ℝ)
    ![A,B]
  rw [Mesh.ringProduct_two, ← Matrix.mul_assoc] at h
  refine h.trans ?_
  rw [Model.spinTotal, colour_eq_bot, mul_sum, ← Equiv.sum_comp (rows 2 n J C).symm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← path_weights, Equiv.apply_symm_apply]
  rw [Fin.prod_univ_two (fun i => (![A,B] : Fin 2 → Matrix (J → C) (J → C) ℝ) i
    (x i (Fin.last (n+1))) (x (finRotate 2 i) 0))]
  rfl

theorem layers_associated :
    Associated (ringProduct fun l => (P 0 l).network.kernel C (P 0 l).d)
      (ringProduct fun l => (P 1 l).network.kernel C (P 1 l).d) :=
  (path_represents P (C := C)).nonneg rfl


def singleLayer (P : Network J E) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : Layer J E :=
  ⟨P,step t n,step_pos ht n⟩

theorem path_associated (Q : Fin 2 → Network J E) {t : Fin 2 → ℝ} (ht : ∀ i, 0 ≤ t i)
    (n : ℕ) :
    Associated ((Q 0).kernel C (step (t 0) n) ^ (n+1))
      ((Q 1).kernel C (step (t 1) n) ^ (n+1)) := by
  simpa only [singleLayer, ringProduct_const] using
    layers_associated (C := C) (fun i (_ : Fin (n+1)) => singleLayer (Q i) (ht i) n)

section

variable (A B : Network J E)

theorem associated {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    Associated (A.heat C a u) (B.heat C b v) := by
  have ht : ∀ i : Fin 2, 0 ≤ (![u,v] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> assumption
  have h := Associated.limit (A.kernel_limit (C := C) u) (B.kernel_limit (C := C) v)
    (Eventually.of_forall fun n => path_associated ![A,B] ht n)
  rw [heat_eq, heat_eq]
  exact h.scale _ _

end

end Network

end Quench.FK
