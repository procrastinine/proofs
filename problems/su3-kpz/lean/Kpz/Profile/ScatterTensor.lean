import Kpz.Profile.ScatterUniversal

/-!
# Cyclic vectors for independent auxiliary actions

If each auxiliary action has a cyclic vector, the elementary tensor is
jointly cyclic. First vary the left vector while fixing the right one,
then vary the right vector with arbitrary left vector. This gives every
product basis vector on the pair.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [DecidableEq d]

def pairVector (x : ι → ℂ) (y : κ → ℂ) (p : ι × κ) : ℂ := x p.1 * y p.2

def tensorLeft (y : κ → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι × κ → ℂ) where
  toFun x := pairVector x y
  map_add' x x' := by ext p; simp [pairVector, add_mul]
  map_smul' c x := by ext p; simp [pairVector, mul_assoc]

def tensorRight (x : ι → ℂ) : (κ → ℂ) →ₗ[ℂ] (ι × κ → ℂ) where
  toFun y := pairVector x y
  map_add' y y' := by ext p; simp [pairVector, mul_add]
  map_smul' c y := by ext p; simp [pairVector, mul_left_comm]

lemma pairVector_aux (A : Matrix ι ι ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    auxHom ι κ A *ᵥ pairVector x y = pairVector (A *ᵥ x) y := by
  funext ⟨i, j⟩
  simp [auxHom_apply, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, pairVector,
    Finset.sum_mul, mul_assoc]

lemma pairVector_site (A : Matrix κ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    siteHom ι κ A *ᵥ pairVector x y = pairVector x (A *ᵥ y) := by
  funext ⟨i, j⟩
  simp [siteHom_apply, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, pairVector,
    Finset.mul_sum, mul_left_comm]

lemma pairVector_norm (x : ι → ℂ) (y : κ → ℂ) :
    star (pairVector x y) ⬝ᵥ pairVector x y = (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, pairVector, Pi.star_apply, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => star (x i) * x i * (star (y j) * y j))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pairVector_single (i : ι) (j : κ) :
    pairVector (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
  funext ⟨u, v⟩
  by_cases h : u = i <;> simp [pairVector, Pi.single_apply, h]

def Cyclic (X : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) : Prop :=
  ∀ K : Submodule ℂ (ι → ℂ), ξ ∈ K → Stable K X → ∀ v, v ∈ K

lemma product_basis_full {K : Submodule ℂ (ι × κ → ℂ)}
    (h : ∀ x y, pairVector x y ∈ K) (v : ι × κ → ℂ) : v ∈ K := by
  have he (i : ι × κ) : Pi.single i (v i) ∈ K := by
    have ht := h (Pi.single i.1 1) (Pi.single i.2 1)
    rw [pairVector_single] at ht
    have he : v i • (Pi.single i 1 : ι × κ → ℂ) = Pi.single i (v i) := by
      funext j
      simp [Pi.single_apply]
    rw [← he]
    exact K.smul_mem _ ht
  simpa only [Finset.univ_sum_single] using K.sum_mem (t := univ) (fun i _ => he i)

variable {X : Matrix d d (Matrix ι ι ℂ)} {Y : Matrix d d (Matrix κ κ ℂ)}
  {ξ : ι → ℂ} {η : κ → ℂ}

lemma Cyclic.pair (hx : Cyclic X ξ) (hy : Cyclic Y η) :
    JointCyclic ((auxHom ι κ).mapMatrix X) ((siteHom ι κ).mapMatrix Y)
      (pairVector ξ η) := by
  intro K hv hA hB
  have hleft (z : ι → ℂ) : pairVector z η ∈ K := by
    apply hx (K.comap (tensorLeft η)) hv _ z
    intro i j y h
    change pairVector (X i j *ᵥ y) η ∈ K
    rw [← pairVector_aux]
    exact hA i j _ h
  apply product_basis_full
  intro z w
  apply hy (K.comap (tensorRight z)) (hleft z) _ w
  intro i j y h
  change pairVector z (Y i j *ᵥ y) ∈ K
  rw [← pairVector_site]
  exact hB i j _ h

end Kpz.Profile.Scatter
