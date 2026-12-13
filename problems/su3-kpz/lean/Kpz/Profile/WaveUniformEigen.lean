module

public import Kpz.Profile.WaveUniformVolume
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The ordered eigenvalues of a Hermitian matrix

Exponentiating a Hermitian matrix gives positive singular values.
Using their logarithms makes the derivative spectrum measurable
without making a measurable choice of eigenbasis.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {A : SquareMatrix n}

def eigen (A : SquareMatrix n) := logarithms (NormedSpace.exp A)

lemma eigen_measurable {X : Type*} [MeasurableSpace X]
    {W : X → SquareMatrix n} (hm : ∀ i j, Measurable (fun x => W x i j)) (k : ℕ) :
    Measurable (fun x => eigen (W x) k) := by
  have hc : Continuous (NormedSpace.exp : SquareMatrix n → SquareMatrix n) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous
  exact logarithms_measurable (W := fun x => NormedSpace.exp (W x))
    (fun i j => entries_measurable hm (hc.matrix_elem i j)) k

lemma eigen_basis (ha : A.IsHermitian) :
    AntitoneOn (eigen A) (Iio n) ∧ ∃ U : SquareMatrix n, Uᴴ * U = 1 ∧
      Uᴴ * A * U = diagonal (fun i => (eigen A i.val : ℂ)) := by
  obtain ⟨U,s,hU,hs,hD,_⟩ := sorted_basis ha
  let g (i : ℕ) := if hi : i < n then s ⟨i,hi⟩ else 0
  have ha' : A = U * diagonal (fun i => (s i:ℂ)) * Uᴴ := by
    have he : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    rw [← hD,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
      Matrix.mul_assoc,he,Matrix.mul_one]
  have h : Singular (NormedSpace.exp A) g := by
    refine ⟨?_,U,Uᴴ,hU,by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU,?_⟩
    · intro i hi j hj hij
      simp only [g,dite_eq_left (mem_Iio.mp hi),dite_eq_left (mem_Iio.mp hj)]
      exact hs hij
    let V : (SquareMatrix n)ˣ := ⟨U,Uᴴ,mul_eq_one_comm.mp hU,hU⟩
    have he : NormedSpace.exp (diagonal (fun i => (s i:ℂ))) = stretches n g := by
      rw [Matrix.exp_diagonal,stretches]
      congr 1
      funext i
      rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]
      simp [g]
    rw [ha',← he]
    exact Matrix.exp_units_conj V _
  have he (i : ℕ) (hi : i < n) : eigen A i = g i := h.logarithms_eq hi
  constructor
  · intro i hi j hj hij
    rw [he i hi,he j hj]
    exact h.sorted hi hj hij
  refine ⟨U,hU,?_⟩
  rw [hD]
  congr 1
  funext i
  rw [he _ i.isLt]
  simp [g]

lemma eigen_square (ha : A.IsHermitian) :
    (trace (A * A)).re = ∑ i ∈ Finset.range n, (eigen A i)^2 := by
  obtain ⟨_,U,hU,he⟩ := eigen_basis ha
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h₁ : trace (A*A) = trace ((Uᴴ * A * U) * (Uᴴ * A * U)) := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one,Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc U,hv,Matrix.one_mul]
  rw [h₁,he,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (eigen A i)^2)]
  exact Finset.sum_congr rfl fun i _ => by simp [pow_two]

end Kpz.Profile.UniformColour.Certificate.Angular
