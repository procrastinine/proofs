module

public import Monitored.Moments

/-!
# Conditional averages for measured gates

The single-gate identity works for any linear readout. After the
two end gates are averaged, only the mass of the intervening matrix
remains. This permits an arbitrary external tensor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace Monitored

variable {Ω I J K L : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integrable_compact {F : Type*} [NormedAddCommGroup F] {f : Ω → F}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orthogonal_average [DecidableEq I] [Fintype I] (Z : I → Ω → ℂ)
    (hZ : ∀ i, Continuous (Z i)) (v : ℝ)
    (h : ∀ i j, (∫ x, conj (Z i x) * Z j x ∂μ) = if i = j then (v : ℂ) else 0)
    (b : I → ℂ) :
    (∫ x, Complex.normSq (∑ i, b i * Z i x) ∂μ) =
      v * ∑ i, Complex.normSq (b i) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, sum_mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp_rw [mul_mul_mul_comm (conj (b i)) _ (b _), integral_const_mul, h]
      simp [mul_comm]
    · intro j _
      exact integrable_compact ((continuous_const.mul (hZ i).star).mul
        (continuous_const.mul (hZ j)))
  · intro i _
    apply integrable_compact
    exact continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hZ i).star).mul (continuous_const.mul (hZ j))

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def readout (R M : Matrix I J ℂ) : ℂ := ∑ i, ∑ j, R i j * M i j

variable [DecidableEq I] [DecidableEq J]
  {T : Ω → Matrix I J ℂ} {v : ℝ}

theorem Isotropic.readout_average (h : Isotropic μ T v) (hc : Continuous T)
    (R : Matrix I J ℂ) :
    (∫ x, Complex.normSq (readout R (T x)) ∂μ) = v * mass R := by
  let Z := fun p : I × J => fun x => T x p.1 p.2
  have hZ (p q : I × J) :
      (∫ x, conj (Z p x) * Z q x ∂μ) = if p = q then (v : ℂ) else 0 := by
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,l⟩
    simpa [Z] using h i j k l
  have he := orthogonal_average Z (fun p => hc.matrix_elem _ _) v hZ
    (fun p => R p.1 p.2)
  simp only [Z, Fintype.sum_prod_type] at he
  rw [mass, sum_comm]
  exact he

theorem Isotropic.sandwich (h : Isotropic μ T v) (hc : Continuous T)
    (A : Matrix K I ℂ) (B : Matrix J L ℂ) :
    (∫ x, mass (A * T x * B) ∂μ) = v * mass A * mass B := by
  have e (k : K) (l : L) (x : Ω) :
      (A * T x * B) k l =
        readout (Matrix.of fun i j => A k i * B j l) (T x) := by
    simp only [Matrix.mul_apply, readout, Matrix.of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hi (l : L) (k : K) :
      Continuous fun x => Complex.normSq ((A * T x * B) k l) :=
    Complex.continuous_normSq.comp (((continuous_const.matrix_mul hc).matrix_mul
      continuous_const).matrix_elem _ _)
  simp only [mass]
  rw [integral_finsetSum _ (fun j _ =>
    integrable_compact (continuous_finsetSum _ fun i _ => hi j i)), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun k _ => integrable_compact (hi l k)), sum_comm
    (f := fun i k => Complex.normSq (A k i)), mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [e k l]
  rw [h.readout_average hc, mass]
  simp only [Matrix.of_apply, map_mul, ← sum_mul, ← mul_sum]

omit [DecidableEq I] [DecidableEq J] in
theorem readout_mul (R : Matrix I J ℂ) (A : Matrix I K ℂ) (B : Matrix K J ℂ) :
    readout R (A * B) = readout (A.transpose * R) B := by
  simp only [readout, Matrix.mul_apply, mul_sum, sum_mul, Matrix.transpose_apply]
  rw [sum_comm, sum_comm (f := fun k j => ∑ i, A i k * R i j * B k j)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem mass_transpose (M : Matrix I J ℂ) : mass M.transpose = mass M := by
  simp only [mass, Matrix.transpose_apply]
  exact sum_comm

/-- The external tensor R only changes the scale. The input and
output matrix labels may follow different distributions. -/
theorem ends_average {Λ : Type*} [TopologicalSpace Λ] [MeasurableSpace Λ]
    [OpensMeasurableSpace Λ] [CompactSpace Λ] {ν : Measure Λ} [IsFiniteMeasure ν]
    [DecidableEq K] [DecidableEq L] {U : Λ → Matrix K L ℂ} {u : ℝ}
    (h : Isotropic μ T v) (hc : Continuous T) (h' : Isotropic ν U u) (hc' : Continuous U)
    (R : Matrix I L ℂ) (A : Matrix J K ℂ) :
    (∫ x, ∫ y, Complex.normSq (readout R (T x * A * U y)) ∂ν ∂μ) =
      (u * v * mass R) * mass A := by
  simp_rw [readout_mul R (T _ * A), h'.readout_average hc', Matrix.transpose_mul]
  rw [integral_const_mul,
    h.transpose.sandwich (by exact hc.matrix_transpose) A.transpose R, mass_transpose]
  ring

end Monitored
