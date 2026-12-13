import Kpz.Profile.ScatterGaugeRuler
import Kpz.Profile.ScatterGaugeSmall

/-!
# Maintaining a spatial increment under refactorization

The rapidities of different copies of a scale need not agree. For
the comparison only their common upper bound matters. In particular
they can all be chosen distinct.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

namespace Ruler

structure Sample (P : Ruler d m Z δ) (α : Type) [Fintype α] where
  label : Fin m → α → RowLabel
  mult : Fin m → α → ℕ
  count : ∀ i, ∑ j, mult i j = P.count i
  width : ∀ i j, (label i j).r = P.width i
  narrow : ∀ i j, Narrow (label i j) δ

namespace Sample

variable {P : Ruler d m Z δ} (A : P.Sample α)

def exponent (i : Fin m) (j : α) : ℤ := A.mult i j

def rounded (N t : ℝ) := fun i j => Scatter.width N (moved (A.label i j) t)
def rapidity (N t : ℝ) := fun i j => N*(moved (A.label i j) t).v

def marks (hd : 2 ≤ d) (N t : ℝ) :=
  spatialRows hd (A.rounded N t) (A.rapidity N t)


variable (ht : t ∈ Icc (0:ℝ) 1) (hn : 0 < N) (hs : ∀ i, 1 ≤ δ*(N*P.width i))
include ht hn hs

lemma interval (i : Fin m) (j : α) :
    let w := A.rounded N t i j
    1 ≤ w ∧ (w:ℝ) ≤ N * P.width i ∧ N * P.width i / 2 ≤ w ∧
      |A.rapidity N t i j| ≤ w := by
  have h := (A.narrow i j).rounded_width ht hn (by rw [A.width];exact hs i)
  rw [A.width] at h
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

theorem widths :
    Widths (A.rounded N t) (A.rapidity N t) (N*δ) := by
  refine ⟨fun i j => (A.interval ht hn hs i j).1,
    fun i j => (A.interval ht hn hs i j).2.2.2,?_,fun i j =>
      (A.interval ht hn hs i j).2.1.trans (mul_le_mul_of_nonneg_left (P.upper i) hn.le)⟩
  intro i k hik j l
  have hu := (A.interval ht hn hs i j).2.1
  have hl := (A.interval ht hn hs k l).2.2.1
  linarith only [hl,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left (P.spacing i k hik) hn.le]

lemma mass_entry (hd : 2 ≤ d) (i : Fin m) (j : α) :
    let B := (A.mult i j:ℝ) * ((N*P.width i)^2/(d+1:ℝ))
    let W := weights (A.marks hd N t) A.exponent i j
    0 ≤ W ∧ |W-B| ≤ ((d:ℝ)+4)*δ*B := by
  intro B W
  have hw := (A.interval ht hn hs i j).1
  have hm : W = (A.mult i j:ℝ)*gam d (A.rounded N t i j) := by
    simp only [W,weights,exponent,Int.cast_natCast,marks,spatialRows,fundamental_variance hd hw]
  rw [hm]
  unfold B
  have hh := (A.narrow i j).rounded_variance ht hn (by rw [A.width];exact hs i) d
  rw [A.width] at hh
  constructor
  · unfold gam;positivity
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem mass_level (hd : 2 ≤ d) (i : Fin m) :
    let c := weights (A.marks hd N t) A.exponent i
    (∑ j, |c j|) ≤ ((1+((d:ℝ)+4)*δ)*Z)*N^2/m ∧
      |(∑ j, c j) - Z*N^2/m| ≤ ((d:ℝ)+4)*δ*(Z*N^2/m) := by
  intro c
  let b := fun j => (A.mult i j:ℝ) * ((N*P.width i)^2/(d+1:ℝ))
  have he : ∑ j, b j = Z*N^2/m := by
    unfold b
    rw [← Finset.sum_mul,← Nat.cast_sum,A.count]
    calc
      _ = (P.count i * P.width i^2)*N^2/(d+1:ℝ) := by ring
      _ = _ := by rw [P.allocation];field_simp
  have hu : |(∑ j, c j)-Z*N^2/m| ≤ ((d:ℝ)+4)*δ*(Z*N^2/m) := by
    rw [← he,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (A.mass_entry ht hn hs hd i j).2)
  refine ⟨?_,hu⟩
  have hn' : ∀ j, 0 ≤ c j := fun j => (A.mass_entry ht hn hs hd i j).1
  simp_rw [fun j => abs_of_nonneg (hn' j)]
  exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hu)).trans_eq (by ring)

end Sample
end Ruler
end Kpz.Profile.Gauge
