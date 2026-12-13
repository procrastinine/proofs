module

public import Quench.Matrices.GramSpectrum

/-!
# Positive spectral shortening for a repeated spin insertion

In a positive semidefinite transfer each ordered pair of eigenvectors
contributes a nonnegative term to a two-point function. The exterior
power can therefore be shortened on any subset of these terms. This
includes the excited sector on both arcs and a zero interior gap.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

def spinWord (A : Matrix X X ℝ) (f g : X → ℝ) (t l : ℕ) :=
  trace (diagonal f * A^t * diagonal g * A^l)

theorem spinWord_swap (A : Matrix X X ℝ) (f g : X → ℝ) (t l : ℕ) :
    spinWord A f g t l = spinWord A g f l t := by
  rw [spinWord, spinWord, mul_assoc (diagonal f * _), mul_assoc (diagonal g * _),
    Matrix.trace_mul_comm]

namespace Gram

variable (h : Gram A)

def entry (f : X → ℝ) (i j : X) := h.unit i ⬝ᵥ (diagonal f *ᵥ h.unit j)

theorem entry_swap (f : X → ℝ) (i j : X) : h.entry f i j = h.entry f j i := by
  rw [entry, entry, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, diagonal_transpose,
    dotProduct_comm]

def piece (f g : X → ℝ) (t l : ℕ) (i j : X) :=
  h.root i ^ l * h.root j ^ t * (h.entry f i j * h.entry g i j)

theorem expand (f g : X → ℝ) (t l : ℕ) :
    spinWord A f g t l = ∑ i, ∑ j, h.piece f g t l i j := by
  rw [spinWord, h.trace_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mulVec_mulVec, eigen_power (h.eigen i), Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← h.basis (diagonal g *ᵥ h.unit i), Matrix.mulVec_sum, Matrix.mulVec_sum,
    dotProduct_smul, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, eigen_power (h.eigen j), Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, piece, h.entry_swap g i j]
  simp only [entry, smul_eq_mul]
  rw [dotProduct_comm (diagonal g *ᵥ h.unit i)]
  ring

def part (s u : Finset X) (f : X → ℝ) (t l : ℕ) :=
  ∑ i ∈ s, ∑ j ∈ u, h.piece f f t l i j

theorem part_univ (f : X → ℝ) (t l : ℕ) :
    h.part univ univ f t l = spinWord A f f t l := (h.expand f f t l).symm

theorem piece_nonneg (f : X → ℝ) (t l : ℕ) (i j : X) : 0 ≤ h.piece f f t l i j :=
  mul_nonneg (mul_nonneg (pow_nonneg (h.root_nonneg _) _) (pow_nonneg (h.root_nonneg _) _))
    (mul_self_nonneg _)

theorem part_nonneg (s u : Finset X) (f : X → ℝ) (t l : ℕ) :
    0 ≤ h.part s u f t l :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => h.piece_nonneg _ _ _ i j

theorem part_swap (s u : Finset X) (f : X → ℝ) (t l : ℕ) :
    h.part s u f t l = h.part u s f l t := by
  rw [part, part, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [piece, piece, h.entry_swap f i j, mul_comm (h.root i ^ t)]

theorem part_le (s u : Finset X) (f : X → ℝ) (t l : ℕ) :
    h.part s u f t l ≤ spinWord A f f t l := by
  rw [← h.part_univ, part, part]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => sum_nonneg fun j _ => h.piece_nonneg _ _ _ _ _))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
    (subset_univ u) (fun j _ _ => h.piece_nonneg _ _ _ _ _)

theorem part_shorten {s : Finset X} (u : Finset X) {b : ℝ} (hb : ∀ i ∈ s, h.root i ≤ b)
    (f : X → ℝ) (t : ℕ) {l k : ℕ} (hk : k ≤ l) :
    h.part s u f t l ≤ b^(l-k) * h.part s u f t k := by
  rw [part,part,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he : h.piece f f t l i j = h.root i^(l-k) * h.piece f f t k i j := by
    unfold piece
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
    simp only [mul_assoc]
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.root_nonneg i) (hb i hi) _)
    (h.piece_nonneg _ _ _ _ _)

theorem shorten {b : ℝ} (hb : ∀ i, h.root i ≤ b) (f : X → ℝ) (t : ℕ)
    {l k : ℕ} (hk : k ≤ l) :
    spinWord A f f t l ≤ b^(l-k) * spinWord A f f t k := by
  rw [← h.part_univ, ← h.part_univ]
  exact h.part_shorten _ (fun i _ => hb i) _ _ hk

theorem centred_split {p : X} {f : X → ℝ} (hc : h.entry f p p = 0) (t l : ℕ) :
    spinWord A f f t l =
      h.part {p} (univ.erase p) f t l + h.part (univ.erase p) {p} f t l +
        h.part (univ.erase p) (univ.erase p) f t l := by
  let D := h.piece f f t l
  have he (i : X) : ∑ j, D i j = D i p + ∑ j ∈ univ.erase p, D i j :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have hz : D p p = 0 := by simp [D,piece,hc]
  rw [h.expand, ← add_sum_erase _ _ (mem_univ p)]
  change (∑ j, D p j) + (∑ i ∈ univ.erase p, ∑ j, D i j) = _
  simp only [he, hz, zero_add, sum_add_distrib, part, sum_singleton]
  rw [add_assoc]

end Gram

end Quench.Heat
