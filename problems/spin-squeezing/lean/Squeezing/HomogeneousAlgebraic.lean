module

public import Squeezing.HomogeneousPolynomial
public import Squeezing.HomogeneousComplete

@[expose] public section

/-!
# Polynomial spin operators in a computational basis
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open Exchange GraphEnergy SpinTraces HybridCasimir OAT Relations

variable {N : ℕ}

def Computational (A : Op N) : Prop :=
  ∀ x y : Config N, (A (EuclideanSpace.single y (1:ℂ))) x ∈ numbers

def labels (N : ℕ) : Config N ≃ Fin (2^N) :=
  Fintype.equivOfCardEq (by simp [Config])

def coordinates (N : ℕ) : OrthonormalBasis (Fin (2^N)) ℂ (Space N) :=
  (EuclideanSpace.basisFun (Config N) ℂ).reindex (labels N)

theorem coordinate_formula (A : Op N) (i j : Fin (2^N)) :
    matrix (coordinates N) A i j =
      (A (EuclideanSpace.single ((labels N).symm j) 1)) ((labels N).symm i) := by
  rw [matrix,LinearMap.toMatrix_apply]
  simp [coordinates,OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

def Pencil (A : ℝ → Op N) : Prop :=
  ∀ i j, Poly (fun t => matrix (coordinates N) (A t) i j)

namespace Pencil

variable {A B : ℝ → Op N} {F : Op N} {f : ℝ → ℂ}

theorem constant (h : Computational F) : Pencil (fun _ => F) := by
  intro i j
  exact Poly.constant (by rw [coordinate_formula];exact h _ _)

theorem one : Pencil (fun _ => (1 : Op N)) := by
  apply constant
  intro x y
  rw [one_apply_eq_self]
  change (Pi.single y (1:ℂ) : Config N → ℂ) x ∈ numbers
  rw [Pi.single_apply]
  split <;> simp

theorem plus (a : Pencil A) (b : Pencil B) : Pencil (fun t => A t + B t) := by
  intro i j
  simp only [matrix,ContinuousLinearMap.toLinearMap_add,map_add,Matrix.add_apply]
  exact (a i j).add (b i j)

theorem minus (a : Pencil A) (b : Pencil B) : Pencil (fun t => A t - B t) := by
  intro i j
  simp only [matrix,ContinuousLinearMap.toLinearMap_sub,map_sub,Matrix.sub_apply]
  exact (a i j).sub (b i j)

theorem negative (a : Pencil A) : Pencil (fun t => -A t) := by
  intro i j
  simp only [matrix,ContinuousLinearMap.toLinearMap_neg,map_neg,Matrix.neg_apply]
  exact (a i j).neg

theorem times (a : Pencil A) (b : Pencil B) : Pencil (fun t => A t * B t) := by
  intro i j
  change Poly (fun t => LinearMap.toMatrix _ _
    ((A t).toLinearMap * (B t).toLinearMap) i j)
  simp only [LinearMap.toMatrix_mul,Matrix.mul_apply]
  exact Poly.sum fun k => (a i k).mul (b k j)

theorem scale (h : Poly f) (a : Pencil A) : Pencil (fun t => f t • A t) := by
  intro i j
  simp only [matrix,ContinuousLinearMap.toLinearMap_smul,map_smul,Matrix.smul_apply,smul_eq_mul]
  exact h.mul (a i j)

theorem constant_scale {c : ℂ} (hc : c ∈ numbers) (a : Pencil A) :
    Pencil (fun t => c • A t) := scale (Poly.constant hc) a

theorem sum {ι : Type*} [Fintype ι] {A : ι → ℝ → Op N} (h : ∀ i, Pencil (A i)) :
    Pencil (fun t => ∑ i, A i t) := by
  classical
  suffices ∀ s : Finset ι, Pencil (fun t => ∑ i ∈ s, A i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact constant fun _ _ => by simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).plus ih

end Pencil

end Squeezing.Homogeneous
