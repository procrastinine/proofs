module

public import Mbl.Heisenberg.Assembly.Conservation
public import Mbl.Heisenberg.Collar.Tensor

/-!
# Conjugation by a commuting family of gates

For a layer of unitaries, a term can be conjugated with just the gates
that need not commute with it. We use this for a single core or cut and
for a pair of cores on either side of a cut.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Λ Γ s : Finset ℤ}

open Collar
open scoped Function

lemma coords_sum {ι : Type*} (U : Op Λ) (s : Finset ι) (f : ι → Op Λ) :
    coords U (∑ i ∈ s, f i) = ∑ i ∈ s, coords U (f i) := by
  simp only [coords,Finset.mul_sum,Finset.sum_mul]

lemma coords_fixed {V X : Op Λ} (hu : V ∈ unitary (Op Λ)) (hx : Commute V X) :
    coords V X = X := by
  simpa [coords] using coords_cancel_left hu hx (1 : Op Λ)

structure Layer (s : Finset ℤ) (Λ : Finset ℤ) where
  op : ℤ → Op Λ
  unit : ∀ i ∈ s, op i ∈ unitary (Op Λ)
  total : ∀ i ∈ s, Commute (op i) (totalUp Λ)
  pair : (s : Set ℤ).Pairwise (Commute on op)

namespace Layer

variable (L : Layer s Λ) {i j : ℤ} {X : Op Λ}

def product := s.noncommProd L.op L.pair

lemma unitary : L.product ∈ _root_.unitary (Op Λ) :=
  Submonoid.noncommProd_mem _ _ _ _ L.unit

lemma conserve : Commute L.product (totalUp Λ) :=
  (s.noncommProd_commute L.op L.pair (totalUp Λ) (fun i h => (L.total i h).symm)).symm

lemma fixed (h : ∀ l ∈ s, Commute (L.op l) X) : coords L.product X = X :=
  coords_fixed L.unitary (s.noncommProd_commute L.op L.pair X (fun i hi => (h i hi).symm)).symm

def erase (i : ℤ) : Layer (s.erase i) Λ where
  op := L.op
  unit l h := L.unit l (mem_of_mem_erase h)
  total l h := L.total l (mem_of_mem_erase h)
  pair _ hx _ hy hne := L.pair (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne

lemma decompose (hi : i ∈ s) : L.product = (L.erase i).product * L.op i :=
  (s.noncommProd_erase_mul hi L.op L.pair).symm

lemma single (hi : i ∈ s) (h : ∀ l ∈ s, l ≠ i → Commute (L.op l) X) :
    coords L.product X = coords (L.op i) X := by
  rw [L.decompose hi,coords_compose,(L.erase i).fixed]
  exact fun l hl => h l (mem_of_mem_erase hl) (mem_erase.mp hl).1

lemma double (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (h : ∀ l ∈ s, l ≠ i → l ≠ j → Commute (L.op l) X) :
    coords L.product X = coords (L.op i * L.op j) X := by
  rw [L.decompose hj,coords_compose,coords_compose,(L.erase j).single (mem_erase.mpr ⟨hne,hi⟩)]
  · rfl
  exact fun l hl he => h l (mem_of_mem_erase hl) he (mem_erase.mp hl).1

def embedTo (h : Λ ⊆ Γ) : Layer s Γ where
  op l := embed h (L.op l)
  unit l hl := unitary_embed h (L.unit l hl)
  total l hl := embed_total h (L.total l hl)
  pair _ hx _ hy hne := (L.pair hx hy hne).map (embed h)

lemma embed_product (h : Λ ⊆ Γ) : embed h L.product = (L.embedTo h).product :=
  s.map_noncommProd L.op L.pair (embed h)

end Layer

end Mbl.Heisenberg.Rotation.Windows
