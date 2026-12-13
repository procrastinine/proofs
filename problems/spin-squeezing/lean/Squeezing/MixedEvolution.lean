module

public import Squeezing.MixedState

@[expose] public section

/-!
# Twisting a density operator by the actual spin Hamiltonian

The operator exponential of $-i\mu Q^2$ has the signed twist phases
in the charge basis. Conjugating the initial mixed product by this
exponential therefore gives the mixture used in the readout formulas.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange HybridGibbs HybridProduct SignedReadout SpinBath
open scoped InnerProductSpace

variable {N : ℕ} {A B U : Op N}

def evolve (U ρ : Op N) := U*ρ*star U

def propagator (A : Op N) (t : ℝ) := NormedSpace.exp ((-Complex.I*(t:ℂ)) • A)

def twist (N : ℕ) (μ : ℝ) := propagator ((jz N)^2) μ

def element (A : Op N) (x y : Config N) : ℂ :=
  ⟪EuclideanSpace.single x 1,A (EuclideanSpace.single y 1)⟫_ℂ

theorem basis_ext {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Space N))
    (h : ∀ i j, ⟪b i,A (b j)⟫_ℂ = ⟪b i,B (b j)⟫_ℂ) : A = B := by
  have he (j : ι) : A (b j) = B (b j) := by
    apply b.repr.injective
    apply PiLp.ext
    intro i
    rw [b.repr_apply_apply,b.repr_apply_apply,h]
  apply ContinuousLinearMap.ext
  intro x
  rw [←b.sum_repr x]
  simp only [map_sum,map_smul,he]

theorem element_ext (h : ∀ x y, element A x y = element B x y) : A = B := by
  apply basis_ext (EuclideanSpace.basisFun (Config N) ℂ)
  simpa only [EuclideanSpace.basisFun_apply,element] using h

theorem element_apply (A : Op N) (x y : Config N) :
    element A x y = A (EuclideanSpace.single y 1) x := by
  simp [element,EuclideanSpace.inner_single_left]

theorem element_projector (v : Space N) (x y : Config N) :
    element (projector v) x y = v x * star (v y) := by
  rw [element_apply,projector_apply,EuclideanSpace.inner_single_right,one_mul]
  change star (v y) * v x = _
  ring

theorem diagonal_basis (f : Config N → ℂ) (x : Config N) :
    diagonal f (EuclideanSpace.single x 1) = f x • EuclideanSpace.single x 1 := by
  apply PiLp.ext
  intro y
  change f y * EuclideanSpace.single x (1:ℂ) y = f x * EuclideanSpace.single x (1:ℂ) y
  by_cases hy : y=x
  · rw [hy]
  · simp [hy]

theorem star_diagonal (f : Config N → ℂ) :
    star (diagonal f) = diagonal (fun x => star (f x)) := by
  apply element_ext
  intro x y
  rw [element,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    diagonal_basis,inner_smul_left,element_apply,diagonal_apply,EuclideanSpace.inner_single_left]
  simp

theorem evolve_diagonal (f : Config N → ℂ) (A : Op N) (x y : Config N) :
    element (evolve (diagonal f) A) x y = f x * star (f y) * element A x y := by
  rw [element_apply,evolve,star_diagonal]
  change f x * A (diagonal (fun z => star (f z)) (EuclideanSpace.single y 1)) x = _
  rw [diagonal_basis,map_smul,element_apply]
  change f x * (star (f y) * A (EuclideanSpace.single y 1) x) = _
  ring

theorem twist_eq (N : ℕ) (μ : ℝ) :
    twist N μ = diagonal (fun x => OAT.ketPhase μ (bathCharge x)) := by
  apply element_ext
  intro x y
  have hQ : jz N (EuclideanSpace.single y 1) =
      ((bathCharge y:ℂ)/2) • EuclideanSpace.single y 1 := by
    rw [jz,diagonal_basis,ChainPhase.z_sum]
  have he : ((-Complex.I*(μ:ℂ)) • ((jz N)^2)) (EuclideanSpace.single y 1) =
      (-((μ*bathCharge y^2/4:ℝ):ℂ)*Complex.I) • EuclideanSpace.single y 1 := by
    change (-Complex.I*(μ:ℂ)) • jz N (jz N (EuclideanSpace.single y 1)) = _
    rw [hQ,map_smul,hQ,smul_smul,smul_smul]
    congr 1
    push_cast
    ring
  rw [element,element,twist,propagator,exp_eigen _ _ _ he,diagonal_basis]
  rfl

theorem twist_ket (b : Config N) (μ : ℝ) : twist N μ (ket b) = twisted b μ := by
  apply PiLp.ext
  intro x
  rw [twist_eq,diagonal_apply,twisted_coord]

theorem evolve_product (U V A : Op N) : evolve (U*V) A = evolve U (evolve V A) := by
  rw [evolve,evolve,evolve,star_mul]
  simp only [mul_assoc]

theorem evolve_projector (U : Op N) (v : Space N) :
    evolve U (projector v) = projector (U v) := by
  apply ContinuousLinearMap.ext
  intro x
  change U (projector v (star U x)) = _
  rw [projector_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,map_smul,projector_apply]

theorem evolve_sum {ι : Type*} [Fintype ι] (U : Op N) (w : ι → ℝ) (A : ι → Op N) :
    evolve U (∑ i, (w i:ℂ) • A i) = ∑ i, (w i:ℂ) • evolve U (A i) := by
  apply ContinuousLinearMap.ext
  intro x
  change U ((∑ i, (w i:ℂ) • A i) (star U x)) = _
  simp only [sum_apply,smul_apply,map_sum,map_smul]
  rfl

theorem twist_mixture (w : Config N → ℝ) (μ : ℝ) :
    evolve (twist N μ) (mixture w 0) = mixture w μ := by
  rw [mixture,evolve_sum]
  simp only [twisted_initial,evolve_projector,twist_ket,mixture]

theorem twist_product (N : ℕ) (p μ : ℝ) :
    evolve (twist N μ) (state N p 0) = state N p μ := twist_mixture _ _

end Squeezing.Mixed
