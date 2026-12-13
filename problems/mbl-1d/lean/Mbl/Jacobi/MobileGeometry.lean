module

public import Mbl.Jacobi.Mobile

/-!
# Field geometry for different mobile sectors

All field expectations in one sector depend on the same vector of
occupation probabilities. It therefore suffices to separate the affine
images of the two occupation cubes. This includes cases in which no
single coordinate separates the cubes by itself.
-/

@[expose] public section
noncomputable section

open Function Matrix Finset

namespace Mbl.Jacobi.Mobile

open Mbl.Localization Memory Memory.Ising Probability

variable {I : Type*} (S T : Mobile I) {κ : ℝ}

/-- The occupation probabilities determine the entire vector of field
expectations. -/
def response (u : Fin S.m → ℝ) (i : I) := (∑ j, S.gain i j * u j) + S.base i

/-- The images of the occupation cubes are separated in the sup norm. -/
def Separated (κ : ℝ) : Prop :=
  ∀ (u : Fin S.m → ℝ) (v : Fin T.m → ℝ),
    (∀ j, u j ∈ Set.Icc 0 1) → (∀ j, v j ∈ Set.Icc 0 1) →
    ∃ i : I, κ ≤ |S.response u i - T.response v i|

def occupation (p : S.Config → ℂ) (j : Fin S.m) := ∑ a, if a j then ‖p a‖ ^ 2 else 0

lemma occupation_mem {p : S.Config → ℂ} (hp : star p ⬝ᵥ p = 1) (j : Fin S.m) :
    S.occupation p j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun a _ => by split <;> positivity, ?_⟩
  rw [← Probability.unit_sum_sq hp]
  refine sum_le_sum fun a _ => ?_
  split <;> simp

private lemma diagonal_mean {J : Type*} [Fintype J] [DecidableEq J] (d : J → ℝ)
    (p : J → ℂ) : (elem p (realDiag d) p).re = ∑ a, d a * ‖p a‖ ^ 2 := by
  have h : elem p (realDiag d) p = ((∑ a, d a * ‖p a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [elem, realDiag, dotProduct, Pi.star_apply, mulVec_diagonal, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [h, Complex.ofReal_re]

lemma response_eq {p : S.Config → ℂ} (hp : star p ⬝ᵥ p = 1) (i : I) :
    (elem p (realDiag (S.coefficient i)) p).re = S.response (S.occupation p) i := by
  rw [diagonal_mean]
  simp only [coefficient, Spin.energy, add_mul, sum_add_distrib, ← mul_sum (a := S.base i),
    Probability.unit_sum_sq hp, mul_one, response, occupation, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  cases a j <;> simp

variable {S T}

lemma Separated.block [Fintype I] [DecidableEq I] (h : S.Separated T κ) :
    S.block.Separated T.block κ := by
  intro x p q
  obtain ⟨i,hi⟩ := h _ _ (S.occupation_mem p.unit) (T.occupation_mem q.unit)
  refine ⟨i, ?_⟩
  rwa [← S.response_eq p.unit, ← T.response_eq q.unit] at hi

lemma Separated.symm (h : S.Separated T κ) : T.Separated S κ := by
  intro v u hv hu
  obtain ⟨i,hi⟩ := h u v hu hv
  exact ⟨i, by rwa [abs_sub_comm]⟩

variable (S T)

/-- Extremal possible field values at i within this sector. -/
def lower (i : I) := (∑ j, min 0 (S.gain i j)) + S.base i
def upper (i : I) := (∑ j, max 0 (S.gain i j)) + S.base i

lemma response_mem {u : Fin S.m → ℝ} (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    S.response u i ∈ Set.Icc (S.lower i) (S.upper i) := by
  constructor
  · exact add_le_add (sum_le_sum fun j _ => by
      rcases le_total 0 (S.gain i j) with h|h
      · rw [min_eq_left h]
        exact mul_nonneg h (hu j).1
      · rw [min_eq_right h]
        nlinarith [(hu j).2]) le_rfl
  · exact add_le_add (sum_le_sum fun j _ => by
      rcases le_total 0 (S.gain i j) with h|h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_right h (hu j).2
      · rw [max_eq_left h]
        exact mul_nonpos_of_nonpos_of_nonneg h (hu j).1) le_rfl

/-- Intervals of field values with a gap κ at one site suffice. This
covers singletons as well as the two-element mobile classes. -/
theorem separated_of_axis {i : I} (h : S.upper i + κ ≤ T.lower i) : S.Separated T κ := by
  intro u v hu hv
  refine ⟨i, ?_⟩
  rw [abs_sub_comm]
  exact le_trans (by linarith [(S.response_mem hu i).2, (T.response_mem hv i).1])
    (le_abs_self _)

end Mbl.Jacobi.Mobile
