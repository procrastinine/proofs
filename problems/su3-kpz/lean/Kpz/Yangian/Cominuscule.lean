import Kpz.Yangian.RootCoordinates

/-!
# Rational labels for products of cominuscule powers

The input is the multiplicity-free list of constituent highest weights
in orthogonal root coordinates, the quadratic Casimir, and the root
length bound for the spin selection rule. The coordinate argument
gives ratios for arbitrary powers s and p, including when they differ.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Rep G ι} {B : Rep G κ} {I J L : Type*}
    [Fintype I] [Fintype J] [Fintype L] {S : PairSpectrum A B J} {s p : ℕ}

/-- Weight data for V(sω) ⊗ V(pω). The positive-root convention
uses γᵢ pairing to one with ω. -/
structure RectangleWeights (S : PairSpectrum A B J) (s p : ℕ) (I L : Type*)
    [Fintype I] [Fintype L] where
  roots : LongRoots I L
  m : J → I → ℕ
  highest : J → L → ℝ
  top : L → ℝ
  ρ : L → ℝ
  offset : ℝ
  bounded : ∀ j i, m j i ≤ min s p
  pairing : ∀ i, top ⬝ᵥ roots.γ i = (s : ℝ) + p
  dominant : ∀ i, 0 ≤ ρ ⬝ᵥ roots.γ i
  coordinates : ∀ j, highest j = top - roots.lower (fun i => m j i)
  distinct : Function.Injective highest
  casimir : ∀ j, S.x j = (highest j ⬝ᵥ highest j + 2 * (ρ ⬝ᵥ highest j) - offset)/2

/-- The distance condition follows from the highest-weight rule. -/
structure Cominuscule (S : PairSpectrum A B J) (s p : ℕ) (I L : Type*)
    [Fintype I] [Fintype L] extends RectangleWeights S s p I L where
  selection : ∀ ⦃j k⦄, S.graph.Adj j k →
    (highest j - highest k) ⬝ᵥ (highest j - highest k) ≤ 2

namespace Cominuscule

variable (C : Cominuscule S s p I L)

def axis (i : I) (n : ℕ) : ℝ :=
  (n : ℝ)^2 - n * ((s : ℝ) + p + C.ρ ⬝ᵥ C.roots.γ i)

lemma axis_diff (i : I) (n : ℕ) :
    C.axis i (n+1) - C.axis i n = -((s : ℝ) + p + C.ρ ⬝ᵥ C.roots.γ i - 2*n - 1) := by
  simp only [axis,Nat.cast_add,Nat.cast_one]
  ring

def chart : Coordinates J I where
  pos := C.m
  axis := C.axis
  base := (C.top ⬝ᵥ C.top + 2 * (C.ρ ⬝ᵥ C.top) - C.offset)/2
  gap j i n hn := by
    have hs : (n : ℝ) + 1 ≤ s := by exact_mod_cast (show n+1 ≤ s by have := C.bounded j i; omega)
    have hp : (n : ℝ) + 1 ≤ p := by exact_mod_cast (show n+1 ≤ p by have := C.bounded j i; omega)
    rw [← sub_ne_zero,C.axis_diff]
    linarith [C.dominant i]

lemma value (j : J) : S.x j = C.chart.value j := by
  rw [C.casimir,C.coordinates,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_sub,dotProduct_comm (C.roots.lower _) C.top,C.roots.lower_norm]
  have h (x : L → ℝ) : x ⬝ᵥ C.roots.lower (fun i => C.m j i) =
      ∑ i, (C.m j i : ℝ) * (x ⬝ᵥ C.roots.γ i) := by
    simp only [LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  rw [h,h]
  simp only [Coordinates.value,chart,axis,C.pairing,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

theorem matches_spectrum : C.chart.Matches S where
  spectral := C.value
  step := fun _ _ e => C.roots.step (C.coordinates _) (C.coordinates _)
    (C.distinct.ne e.ne) (C.selection e)

theorem phases (r : J) : S.Labels r (C.chart.labels r) := C.matches_spectrum.phases r

/-- Explicit interaction eigenvalues, with the empty diagram giving
zero energy. -/
theorem energy (j : J) :
    C.chart.energy j = -4 * ∑ i, ∑ n ∈ Finset.range (C.m j i),
      1 / ((s : ℝ) + p + C.ρ ⬝ᵥ C.roots.γ i - 2*n - 1) := by
  simp only [Coordinates.energy,Coordinates.diff,chart,C.axis_diff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  rw [div_neg]
  ring

theorem physical_rule {d : ℕ} {V : Rep G (Fin d)} {T : TensorSquare V J}
    (D : Cominuscule T.pair p p I L) : T.Rule D.chart.energy 8 :=
  Coordinates.rule D.matches_spectrum

end Cominuscule

end Kpz.Yangian
