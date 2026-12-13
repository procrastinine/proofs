module

public import Mbl.Memory.Locality
public import Mbl.Memory.ProductField

/-!
# A local gap bound for classical Ising energies

For a transition in a set of spins, only the two corresponding words on
that set and one shared boundary word matter. The size of the ambient
system does not enter the probability estimate. The fields may be
dependent provided each participating field has a conditional concentration
bound.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} {S T : Finset I} {W : Bits I → ℝ}

variable [DecidableEq I]

theorem Outside.flip_both {x y : Bits I} (h : Outside S x y) (i : I) :
    Outside S (flip i x) (flip i y) := by
  intro j hj
  simp only [flip, h j hj]

/-- Exterior spins on the boundary of an active region can be frozen by
setting their transverse fields to zero. -/
theorem Influence.spread {U : Finset I} {V : I → ℝ} (h : Influence W S T)
    (hV : ∀ i ∈ T, V i ≠ 0 → i ∈ U) : Spread W V S U := by
  intro i hv hi x y hxy
  have hn (j : I) (hj : j ∈ T) : j ≠ i := by
    rintro rfl
    exact hi (hV j hj hv)
  exact h _ _ (hxy.flip_both i) _ _ hxy
    (fun j hj => flip_other (hn j hj) x) (fun j hj => flip_other (hn j hj) y)

variable [Fintype I]

/-- Eigenvalues of a single-site Pauli Z field. -/
def spinValue (_i : I) (b : Bool) : ℝ := if b then 1 else -1

/-- Classical Ising energy with on-site fields `h` and a deterministic
interaction `W`, which can contain terms involving several spins. -/
def energy (W : Bits I → ℝ) (h : I → ℝ) (x : Bits I) : ℝ :=
  ProductSystem.energy W spinValue h x

omit [DecidableEq I] in
theorem Influence.energy (hW : Influence W S T) (hst : S ⊆ T) (h : I → ℝ) :
    Influence (Ising.energy W h) S T :=
  ProductSystem.energy_influence hW hst spinValue h

omit [DecidableEq I] in
theorem energy_measurable (W : Bits I → ℝ) (x : Bits I) :
    Measurable (fun h => energy W h x) :=
  ProductSystem.energy_measurable W spinValue x

theorem energy_update (W : Bits I → ℝ) (x : Bits I) (h : I → ℝ) (i : I) (s t : ℝ) :
    energy W (Function.update h i s) x - energy W (Function.update h i t) x =
      spin i x * (s - t) := ProductSystem.energy_update W spinValue x h i s t

omit [DecidableEq I] [Fintype I] in
theorem spin_diff {i : I} {x y : Bits I} (h : x i ≠ y i) : |spin i x - spin i y| = 2 := by
  cases hx : x i <;> cases hy : y i <;> first | exact (h (hx.trans hy.symm)).elim | norm_num [spin, hx, hy]

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞} {δ : ℝ}

/-- Conditioning at any differing spin gives exactly one interval of
length `δ` in that field, regardless of the interaction. -/
theorem energy_pair_measure (W : Bits I → ℝ) {x y : Bits I} {i : I}
    (hi : ConditionalBound μ i q) (hxy : x i ≠ y i) (hδ : 0 ≤ δ) :
    μ {h | |energy W h x - energy W h y| ≤ δ} ≤ q δ := by
  exact (ProductSystem.energy_pair_measure (z := spinValue) (x := x) (y := y)
    W hi (spin_diff hxy).ge (by norm_num) hδ).trans_eq (by congr 1; ring)

/-- Only the fields in the support of the transition require regularity.
The exponent counts two words on `S` and one shared word on its boundary. -/
theorem gap_failure_measure (hW : Influence W S T) (hst : S ⊆ T)
    (hμ : ∀ i ∈ S, ConditionalBound μ i q) (hδ : 0 ≤ δ) :
    μ {h | ¬ Gap (energy W h) S δ} ≤ (2 : ℝ≥0∞) ^ (T.card + S.card) * q δ := by
  have hz (i : I) (_hi : i ∈ S) (a b : Bool) (h : a ≠ b) :
      2 ≤ |spinValue i a - spinValue i b| := by
    cases a <;> cases b <;> first | exact (h rfl).elim | norm_num [spinValue]
  refine (ProductSystem.gap_failure_measure (q := 2) hW hst (fun _ _ => le_rfl)
    hz hμ (by norm_num) hδ).trans_eq ?_
  rw [show 2 * δ / 2 = δ by ring, Nat.cast_ofNat]

end Ising
end Mbl.Memory
