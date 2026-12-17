import Kpz.ThermalState.BlockStack

/-!
# Finite block compositions

A composition is a list of block lengths, each encoded by one less
than its physical length. The product of their probabilities sums to
the renewal mass when the total number of sites is prescribed.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- All decompositions of a free interval into consecutive blocks. -/
def pieces : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (range (n+1)).biUnion fun j => (pieces (n-j)).image (List.cons j)
termination_by n => n
decreasing_by omega

theorem span_append (js ks : List ℕ) (m : ℕ) :
    span (js ++ ks) m = span js (span ks m) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.cons_append, span, span, ih]

theorem span_eq (js : List ℕ) (m : ℕ) : span js m = span js 0 + m := by
  induction js with
  | nil => exact (zero_add m).symm
  | cons j js ih => rw [span, span, ih]; omega

theorem mem_pieces (n : ℕ) (js : List ℕ) : js ∈ pieces n ↔ span js 0 = n := by
  induction js generalizing n with
  | nil =>
    cases n with
    | zero => simp [pieces, span]
    | succ n => simp [pieces, span]
  | cons j js ih =>
    cases n with
    | zero => simp [pieces, span]
    | succ n =>
      simp only [pieces, mem_biUnion, mem_range, mem_image, List.cons.injEq, span]
      constructor
      · rintro ⟨i,hi,ys,he,rfl,rfl⟩
        rw [ih] at he
        omega
      · intro h
        exact ⟨j, by omega, js, (ih _).mpr (by omega), rfl, rfl⟩

theorem sum_pieces {E : Type*} [AddCommMonoid E] (f : List ℕ → E) (n : ℕ) :
    ∑ js ∈ pieces (n+1), f js =
      ∑ j ∈ range (n+1), ∑ js ∈ pieces (n-j), f (j::js) := by
  rw [pieces, sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro i _ j _ hij
    refine disjoint_left.mpr fun js hi hj => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    exact hij (List.cons.inj hv).1.symm

namespace Law
variable (L : Law)

/-- Probability of a specified finite list of successive lengths. -/
def product (js : List ℕ) := (js.map L.w).prod

@[simp] theorem product_nil : L.product [] = 1 := by simp [product]

@[simp] theorem product_cons (j : ℕ) (js : List ℕ) :
    L.product (j::js) = L.w j * L.product js := by simp [product]

theorem product_pos (js : List ℕ) : 0 < L.product js := by
  induction js with
  | nil => rw [product_nil]; exact zero_lt_one
  | cons j js ih => rw [product_cons]; exact mul_pos (L.wpos _) ih

theorem product_mass (n : ℕ) : ∑ js ∈ pieces n, L.product js = L.u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [pieces, L.start]
    | succ n =>
      rw [sum_pieces, L.recurrence]
      refine sum_congr rfl fun j _ => ?_
      simp only [product_cons, ← Finset.mul_sum, ih (n-j) (by omega)]

/-- Free interval conditioned to have a renewal at its endpoint. -/
def conditioned (n : ℕ) (js : List ℕ) := L.product js / L.u n

theorem conditioned_pos (n : ℕ) (js : List ℕ) : 0 < L.conditioned n js :=
  div_pos (L.product_pos _) (L.upos _)

theorem conditioned_mass (n : ℕ) : ∑ js ∈ pieces n, L.conditioned n js = 1 := by
  simp only [conditioned, ← Finset.sum_div, L.product_mass, div_self (L.upos _).ne']

end Law
end Kpz.ThermalState.Block
