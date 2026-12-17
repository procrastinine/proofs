import Kpz.Yangian.ColumnDistance

/-!
# Rational labels of symplectic fundamental squares

Use the two-column decomposition with highest weights
ω_{u-v}+ω_{u+v}. The swap parity and the ℓ¹ length of a root
give the single-coordinate edge rule. The Casimir separates into
two one-variable polynomials, yielding consistent phases on
all cycles of the tensor-product graph.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type*} [Fintype J] {S : TensorSquare V J}

/-- The weight, swap and Casimir data for a summand in the square
of the r-th symplectic fundamental representation of rank n. -/
structure SymplecticWeights (S : TensorSquare V J) (n r : ℕ) where
  u : J → ℕ
  v : J → ℕ
  low : ∀ j, v j ≤ u j
  upper : ∀ j, u j ≤ r
  width : ∀ j, u j + v j ≤ n
  parity : ∀ j, S.ε j = (-1 : ℝ)^((r-u j+v j)%2)
  casimir : ∀ j, S.C j = (u j : ℝ) * (2*n+3-u j) - v j * ((v j : ℝ)+1)

/-- The distance condition follows from the highest-weight rule. -/
structure SymplecticSquare (S : TensorSquare V J) (n r : ℕ)
    extends SymplecticWeights S n r where
  selection : ∀ ⦃j k⦄, S.graph.Adj j k →
    ∑ t ∈ Finset.range n, Columns.distance (Columns.row (u j) (v j) t)
      (Columns.row (u k) (v k) t) ≤ 2

namespace SymplecticSquare

variable (D : SymplecticSquare S n r)

def axis (n : ℕ) : Bool → ℕ → ℝ
  | false, u => (u : ℝ) * (2*n+3-u)/2
  | true, v => -((v : ℝ) * (v+1))/2

lemma horizontal (n u : ℕ) :
    axis n false (u+1) - axis n false u = (n : ℝ) + 1 - u := by
  simp only [axis,Nat.cast_add,Nat.cast_one]
  ring

lemma vertical (n v : ℕ) :
    axis n true (v+1) - axis n true v = -((v : ℝ)+1) := by
  simp only [axis,Nat.cast_add,Nat.cast_one]
  ring

def chart : Coordinates J Bool where
  pos j b := if b then D.v j else D.u j
  axis := axis n
  base := -S.shift/2
  gap j b l hl := by
    rw [← sub_ne_zero]
    cases b with
    | false =>
      rw [horizontal]
      have hu : l < D.u j := hl
      have hn : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by have := D.width j; omega)
      linarith
    | true =>
      rw [vertical]
      exact neg_ne_zero.mpr (by positivity)

lemma spectral (j : J) : S.pair.x j = D.chart.value j := by
  simp only [TensorSquare.pair,D.casimir,Coordinates.value,chart,Fintype.sum_bool,axis,
    Bool.false_eq_true,↓reduceIte]
  ring

lemma step {j k : J} (he : S.graph.Adj j k) :
    ∃ i, UnitStep (D.chart.pos j) (D.chart.pos k) i ∨
      UnitStep (D.chart.pos k) (D.chart.pos j) i := by
  have hp : (r-D.u j+D.v j)%2 ≠ (r-D.u k+D.v k)%2 := by
    intro h
    have hn := S.edge_parity he
    rw [D.parity,D.parity,h,← D.parity] at hn
    exact S.parity_ne_zero k (by linarith)
  have hd := Columns.single_step (D.width j) (D.width k) (D.low j) (D.low k)
    (D.upper j) (D.upper k) (D.selection he) hp
  rcases hd with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨false,.inl ⟨hu,?_⟩⟩
    intro i hi
    cases i
    · exact (hi rfl).elim
    · exact hv
  · refine ⟨false,.inr ⟨hu,?_⟩⟩
    intro i hi
    cases i
    · exact (hi rfl).elim
    · exact hv.symm
  · refine ⟨true,.inl ⟨hv,?_⟩⟩
    intro i hi
    cases i
    · exact hu
    · exact (hi rfl).elim
  · refine ⟨true,.inr ⟨hv,?_⟩⟩
    intro i hi
    cases i
    · exact hu.symm
    · exact (hi rfl).elim

theorem matches_spectrum : D.chart.Matches S.pair where
  spectral := D.spectral
  step := by rw [S.pair_graph]; exact fun _ _ he => D.step he

theorem phases (r₀ : J) : S.pair.Labels r₀ (D.chart.labels r₀) := D.matches_spectrum.phases r₀

theorem physical_rule : S.Rule D.chart.energy 8 := Coordinates.rule D.matches_spectrum

end SymplecticSquare

end Kpz.Yangian
