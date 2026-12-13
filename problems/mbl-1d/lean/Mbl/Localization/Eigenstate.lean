module

public import Mbl.Probability.Diagonalization
public import Mbl.Probability.Packet

/-!
# From a simple spectral basis to arbitrary normalized states

At a simple spectrum each normalized eigenstate differs from one
column of any given unitary eigenbasis by a scalar of modulus one.
This transfers both measurement probabilities and arbitrary operator
expectations to the original state, without any choice of its phase.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix Mbl.Memory Mbl.Probability
open Function (Injective)

namespace Generic

variable {K : Type*} [Fintype K] [DecidableEq K]
    {H W : Matrix K K ℂ} {E : K → ℝ}

/-- A choice of spectral label for an arbitrary eigenstate. -/
structure Label (W : Matrix K K ℂ) (E : K → ℝ) (p : State H) (i : K) : Prop where
  energy : p.energy = E i
  phase : ∃ z : ℂ, star z * z = 1 ∧ p.vec = z • W.col i

/-- Uniqueness up to phase in a simple spectrum. -/
theorem exists_label (hW : W ∈ unitary (Matrix K K ℂ)) (hE : coords W H = realDiag E)
    (hi : Injective E) (p : State H) : ∃! i, Label W E p i := by
  let v := star W *ᵥ p.vec
  have hv : star v ⬝ᵥ v = 1 := (HasLevels.dot_change hW _ _).trans p.unit
  obtain ⟨i, hi'⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    rw [show v = 0 from funext hn, dotProduct_zero] at hv
    exact zero_ne_one hv
  have he := HasLevels.supported hW hE p i hi'
  have hs (j : K) (hj : j ≠ i) : v j = 0 := by
    by_contra hn
    exact hj (hi ((HasLevels.supported hW hE p j hn).symm.trans he))
  rw [dotProduct, Finset.sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hj => by rw [hs j hj, mul_zero]), Pi.star_apply] at hv
  refine ⟨i, ⟨he, v i, hv, ?_⟩, fun j h => hi (h.energy.symm.trans he)⟩
  have hp : W *ᵥ v = p.vec := by
    rw [show v = star W *ᵥ p.vec from rfl, mulVec_mulVec,
      (Unitary.mem_iff.mp hW).2, one_mulVec]
  rw [← hp]
  funext k
  rw [mulVec, dotProduct, Finset.sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hj => by rw [hs j hj, mul_zero]), Pi.smul_apply, smul_eq_mul, col_apply, mul_comm]

variable {p : State H} {i : K}

omit [DecidableEq K] in
lemma Label.mass (h : Label W E p i) (j : K) :
    Complex.normSq (p.vec j) = Complex.normSq (W j i) := by
  obtain ⟨z, hz, he⟩ := h.phase
  have hn : Complex.normSq z = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hz]
  rw [he, Pi.smul_apply, smul_eq_mul, col_apply, Complex.normSq_mul, hn, one_mul]

omit [DecidableEq K] in
lemma Label.expectation (h : Label W E p i) (D : Matrix K K ℂ) :
    elem p.vec D p.vec = coords W D i i := by
  obtain ⟨z, hz, he⟩ := h.phase
  rw [he, ← Packet.col_elem, elem, elem, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_smul, hz, one_smul]

lemma Label.action (h : Label W E p i) (hW : W ∈ unitary (Matrix K K ℂ))
    {Q : Matrix K K ℂ} {f : K → ℝ} (hq : coords W Q = realDiag f) :
    Q *ᵥ p.vec = (f i : ℂ) • p.vec := by
  obtain ⟨z, _, he⟩ := h.phase
  rw [he, mulVec_smul, Packet.col_eigen hW hq, smul_comm]

end Generic

end Mbl.Localization
