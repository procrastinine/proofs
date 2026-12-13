module

public import Mbl.Jacobi.SpinLevels
public import Mbl.Jacobi.Sectors
public import Mbl.Probability.Diagonal

/-!
# Exchange chains in a conserved sector

A choice of conserved labels determines the number and ordering of
the mobile sites, their hopping amplitudes, a constant offset and the
affine dependence of their energies on the fields. The single-particle
potentials may involve several fields each. The bit configurations
refer to mobile sites only, so a sector with no mobile sites is allowed.
-/

@[expose] public section
noncomputable section

open Function Matrix Finset

namespace Mbl.Jacobi

open Mbl.Localization Memory Memory.Ising Probability

/-- Microscopic data for one sector. The hopping terms use the edge
coefficients of the real chain, with a fixed phase on each configuration. -/
structure Mobile (I : Type*) where
  m : ℕ
  chain : Chain m
  phase : Bits (Fin m) → unitary ℂ
  offset : ℝ
  shift : Fin m → ℝ
  base : I → ℝ
  gain : I → Fin m → ℝ

namespace Mobile

variable {I : Type*} (S : Mobile I)

/-- A configuration of the mobile sites in this sector. -/
abbrev Config := Bits (Fin S.m)

/-- The coefficient of the field at i in a physical configuration. -/
def coefficient (i : I) (a : S.Config) := Spin.energy (S.gain i) a + S.base i

/-- Each mobile potential has a field coordinate changing that potential
alone, with speed at least κ. Other field coordinates are unrestricted. -/
def Active (κ : ℝ) : Prop :=
  ∀ j, ∃ i, κ ≤ |S.gain i j| ∧ ∀ k, k ≠ j → S.gain i k = 0

variable [Fintype I]

def scalar (x : I → ℝ) : ℝ := S.offset + ∑ i, x i * S.base i

def potential (x : I → ℝ) (j : Fin S.m) : ℝ := S.shift j + ∑ i, x i * S.gain i j

def diagonalEnergy (x : I → ℝ) (a : S.Config) :=
  Spin.energy (S.potential x) a + S.scalar x

/-- The Hamiltonian in the original spin basis. -/
def hamiltonian (x : I → ℝ) : Spin.Operator (Fin S.m) :=
  coords (gauge S.phase) (Spin.exchange S.chain.hopping) + realDiag (S.diagonalEnergy x)

/-- All many-body eigenvalues with multiplicity. -/
def energy (x : I → ℝ) (a : S.Config) :=
  S.chain.spinLevels (S.potential x) a + S.scalar x

theorem spectrum (x : I → ℝ) : HasLevels (S.hamiltonian x) (S.energy x) := by
  have h := (S.chain.twistedSpin_levels S.phase (S.potential x)).add_scalar (S.scalar x)
  have he : S.hamiltonian x =
      S.chain.twistedSpin S.phase (S.potential x) + S.scalar x • (1 : Spin.Operator (Fin S.m)) := by
    rw [hamiltonian, Chain.twistedSpin, add_assoc]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst b
      simp [realDiag, diagonalEnergy, Complex.real_smul]
    · simp [realDiag, hab]
  rwa [← he] at h

theorem potential_continuous : Continuous S.potential := by
  unfold potential
  fun_prop

theorem energy_continuous (a : S.Config) : Continuous (fun x => S.energy x a) :=
  ((S.chain.spinLevels_continuous a).comp S.potential_continuous).add
    (show Continuous S.scalar by unfold scalar; fun_prop)

theorem hamiltonian_continuous : Continuous S.hamiltonian := by
  have h (a : S.Config) : Continuous (fun x => Spin.energy (S.potential x) a) := by
    unfold Spin.energy
    refine continuous_finsetSum _ fun j _ => ?_
    by_cases ha : a j = true
    · simp only [ha, ite_true]
      exact (continuous_apply j).comp S.potential_continuous
    · simp only [ha]
      exact continuous_const
  unfold hamiltonian realDiag diagonalEnergy
  refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun a => ?_))
  exact Complex.continuous_ofReal.comp ((h a).add (by unfold scalar; fun_prop))

variable [DecidableEq I]

private lemma affine_update (x b : I → ℝ) (i : I) (t : ℝ) :
    ∑ k, update x i t k * b k = (∑ k, x k * b k) + (t - x i) * b i := by
  have h : (∑ k, update x i t k * b k) - ∑ k, x k * b k = (t - x i) * b i := by
    rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
    · rw [update_self]
      ring
    · intro k _ hk
      rw [update_of_ne hk, sub_self]
  exact sub_eq_iff_eq_add'.mp h

lemma potential_update (x : I → ℝ) (i : I) (t : ℝ) (j : Fin S.m) :
    S.potential (update x i t) j = S.potential x j + (t - x i) * S.gain i j := by
  unfold potential
  rw [affine_update x (fun k => S.gain k j), add_assoc]

lemma scalar_update (x : I → ℝ) (i : I) (t : ℝ) :
    S.scalar (update x i t) = S.scalar x + (t - x i) * S.base i := by
  unfold scalar
  rw [affine_update, add_assoc]

lemma diagonalEnergy_update (x : I → ℝ) (i : I) (t : ℝ) (a : S.Config) :
    S.diagonalEnergy (update x i t) a =
      S.diagonalEnergy x a + (t - x i) * S.coefficient i a := by
  have h : Spin.energy (S.potential (update x i t)) a =
      Spin.energy (S.potential x) a + (t - x i) * Spin.energy (S.gain i) a := by
    unfold Spin.energy
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases a j <;> simp [potential_update]
  unfold diagonalEnergy coefficient
  rw [h, S.scalar_update]
  ring

theorem hamiltonian_update (x : I → ℝ) (i : I) (t : ℝ) :
    S.hamiltonian (update x i t) =
      S.hamiltonian x + ((t - x i : ℝ) : ℂ) • realDiag (S.coefficient i) := by
  rw [hamiltonian, hamiltonian, add_assoc]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst b
    simp [realDiag, diagonalEnergy_update]
  · simp [realDiag, hab]

/-- A block realizing the physical energies and the actual field
derivatives of the Hamiltonian. -/
def block : SpectralBlock I S.Config where
  H := S.hamiltonian
  B i := realDiag (S.coefficient i)
  levels := S.energy
  spectrum := S.spectrum
  continuous := S.hamiltonian_continuous
  continuous_levels := S.energy_continuous
  line := S.hamiltonian_update

end Mobile

end Mbl.Jacobi
