module

public import Squeezing.ProtectedChain

@[expose] public section


/-! # Zero transverse mean throughout the actual path quench

The product of all Pauli X operators flips every computational-basis bit.
It commutes with the Hamiltonian, fixes the input state, and changes the sign
of every transverse component. Its common phase relative to a π rotation
does not affect the conjugation of observables. -/

noncomputable section
namespace Squeezing.Parity
open ChainOperators Exchange ProtectedChain
open scoped BigOperators InnerProductSpace

def complement {N : ℕ} (x : Config N) : Config N := fun i => !(x i)

def bitFlip (N : ℕ) : Equiv.Perm (Config N) where
  toFun := complement
  invFun := complement
  left_inv x := by funext i; simp [complement]
  right_inv x := by funext i; simp [complement]

def allX (N : ℕ) : Space N ≃ₗᵢ[ℂ] Space N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitFlip N)

@[simp] theorem allX_apply {N : ℕ} (v : Space N) (x : Config N) :
    allX N v x = v (complement x) := rfl

theorem z_complement {N : ℕ} (x : Config N) (i : Fin N) :
    z (complement x) i = -z x i := by
  cases h : x i <;> norm_num [complement,z,h]

theorem bonds_complement (n : ℕ) (x : Config (n+2)) :
    bonds n (complement x) = bonds n x := by simp [bonds,z_complement]

theorem allX_swap {N : ℕ} (i : Fin (N-1)) (v : Space N) :
    allX N (swapOp i v) = swapOp i (allX N v) := rfl

theorem allX_flip {N : ℕ} (i : Fin N) (v : Space N) :
    allX N (flipUnitary i v) = flipUnitary i (allX N v) := by
  apply PiLp.ext
  intro x
  change v ((ChainOperators.flip i).symm (complement x)) = v (complement ((ChainOperators.flip i).symm x))
  apply congrArg (fun y : Config N => v y)
  funext j
  by_cases h : j=i <;> simp [ChainOperators.flip,complement,h]

theorem allX_hamiltonian (n : ℕ) (ε : ℝ) (v : Space (n+2)) :
    allX (n+2) (chainH n ε v) = chainH n ε (allX (n+2) v) := by
  have hH : allX (n+2) (exchangeH (n+2) v) = exchangeH (n+2) (allX (n+2) v) := by
    simp only [exchangeH, sum_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sum, map_sub, allX_swap]
  have hV : allX (n+2) (zz n v) = zz n (allX (n+2) v) := by
    apply PiLp.ext
    intro x
    change bonds n (complement x) * _ = bonds n x * _
    rw [bonds_complement]
    rfl
  simp only [chainH, add_apply, smul_apply,
    map_add,map_smul,hH,hV]

theorem actual_even (n : ℕ) (ε t : ℝ) : allX (n+2) (actual n ε t) = actual n ε t := by
  let : InnerProductSpace ℝ (Space (n+2)) := InnerProductSpace.complexToReal
  let C := (allX (n+2)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let G := Protection.generator (chainH n ε)
  have hc (y : Space (n+2)) : C (G y) = G (C y) := by
    change allX (n+2) ((-Complex.I) • chainH n ε y) = (-Complex.I) • chainH n ε (allX (n+2) y)
    rw [map_smul,allX_hamiltonian]
  have hx : C (plusX (n+2)) = plusX (n+2) := rfl
  have he := Protection.flow_intertwines G G C hc (plusX (n+2)) t
  rw [hx] at he
  exact he

theorem allX_transverse_site {N : ℕ} (i : Fin N) (u v : ℝ) (ψ : Space N) :
    allX N (transverseSite i u v ψ) = -transverseSite i u v (allX N ψ) := by
  let Z := diagonal (fun x : Config N => z x i)
  have hZ (φ : Space N) : allX N (Z φ) = -Z (allX N φ) := by
    apply PiLp.ext
    intro x
    change z (complement x) i * φ (complement x) = -(z x i * φ (complement x))
    rw [z_complement, neg_mul]
  change allX N (Z ((v:ℂ) • ψ + (-(u:ℂ)*Complex.I) • flipUnitary i ψ)) =
    -Z ((v:ℂ) • allX N ψ + (-(u:ℂ)*Complex.I) • flipUnitary i (allX N ψ))
  rw [hZ,map_add,map_smul,map_smul,allX_flip]

theorem allX_transverse {N : ℕ} (u v : ℝ) (ψ : Space N) :
    allX N (transverse N u v ψ) = -transverse N u v (allX N ψ) := by
  simp only [transverse, sum_apply,map_sum,allX_transverse_site,Finset.sum_neg_distrib]

/-- The whole y-z plane is perpendicular to the exact mean spin of the true
state at every preparation time and anisotropy. -/
theorem actual_transverse_mean (n : ℕ) (ε t u v : ℝ) :
    inner ℂ (actual n ε t) (transverse (n+2) u v (actual n ε t)) = 0 := by
  let ψ := actual n ε t
  have hi := (allX (n+2)).inner_map_map ψ (transverse (n+2) u v ψ)
  have hp : allX (n+2) ψ = ψ := actual_even n ε t
  rw [hp,allX_transverse,hp,inner_neg_right] at hi
  linear_combination -hi/2

end Squeezing.Parity
