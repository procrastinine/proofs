module

public import Mbl.Jacobi.MinMax

/-!
# A local formula for an eigenvector without a choice of signs

At a simple eigenvalue, compare a nearby eigenvector with every member
of the original eigenbasis. The off-diagonal overlaps can be eliminated
using the one-site identity. This gives an exact expression for the
nearby vector up to one scalar factor, which cancels in all observables.
The formula will allow differentiation without assuming any regularity
of the eigenbasis selected by the spectral theorem.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function Filter
open scoped Topology

namespace Mbl.Jacobi

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (x : I → ℝ)

/-- A real eigenbasis for a symmetric matrix with added diagonal x. -/
abbrev sampledBasis := Localization.modeBasis hA x

namespace Branch

variable (i a : I)

/-- An ordered level as the coordinate i is replaced by t. -/
def energy (t : ℝ) := levels hA (update x i t) a

def vector (t : ℝ) := (sampledBasis hA (update x i t)).entry a

def overlap (t : ℝ) := (sampledBasis hA x).entry a ⬝ᵥ vector hA x i a t

/-- The reduced resolvent at the moving energy, in the original basis. -/
def green (j : I) (t : ℝ) :=
  let u := (sampledBasis hA x).entry
  ∑ b ∈ univ.erase a, u b i * u b j / (energy hA x i a t - levels hA x b)

/-- Denominator obtained by solving the equation at the varied site. -/
def denominator (t : ℝ) := 1 - (t - x i) * green hA x i a i t

def amplitude (t : ℝ) := (sampledBasis hA x).entry a i / denominator hA x i a t

def chart (j : I) (t : ℝ) := (sampledBasis hA x).entry a j +
  (t - x i) * (amplitude hA x i a t * green hA x i a j t)

def squareNorm (t : ℝ) := ∑ j, chart hA x i a j t ^ 2

/-- The level label a stays clear of all other original energies, and
the scalar equation at i is invertible. -/
def Regular (t : ℝ) : Prop :=
  (∀ b, b ≠ a → energy hA x i a t ≠ levels hA x b) ∧ denominator hA x i a t ≠ 0

@[simp] lemma energy_self : energy hA x i a (x i) = levels hA x a := by
  rw [energy, update_eq_self]

@[simp] lemma denominator_self : denominator hA x i a (x i) = 1 := by
  simp [denominator]

@[simp] lemma amplitude_self :
    amplitude hA x i a (x i) = (sampledBasis hA x).entry a i := by simp [amplitude]

@[simp] lemma chart_self (j : I) :
    chart hA x i a j (x i) = (sampledBasis hA x).entry a j := by simp [chart]

lemma unit (a : I) : ∑ j, (sampledBasis hA x).entry a j ^ 2 = 1 := by
  simpa only [sq, ite_true] using (sampledBasis hA x).orthogonal a a

@[simp] lemma squareNorm_self : squareNorm hA x i a (x i) = 1 := by
  simp [squareNorm, unit]

lemma energy_continuous : Continuous (energy hA x i a) := levels_update_continuous hA x i a

lemma green_continuous (hs : Injective (levels hA x)) (j : I) :
    ContinuousAt (green hA x i a j) (x i) := by
  unfold green
  dsimp only
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun b hb => ?_
  exact tendsto_const_nhds.div ((energy_continuous hA x i a).continuousAt.tendsto.sub
    tendsto_const_nhds) (by rw [energy_self]; exact sub_ne_zero.mpr (hs.ne (mem_erase.mp hb).1.symm))

lemma denominator_continuous (hs : Injective (levels hA x)) :
    ContinuousAt (denominator hA x i a) (x i) :=
  continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul
    (green_continuous hA x i a hs i))

lemma amplitude_continuous (hs : Injective (levels hA x)) :
    ContinuousAt (amplitude hA x i a) (x i) :=
  continuousAt_const.div (denominator_continuous hA x i a hs) (by simp)

theorem eventually_regular (hs : Injective (levels hA x)) :
    ∀ᶠ t in 𝓝 (x i), Regular hA x i a t := by
  refine Filter.Eventually.and (eventually_all.mpr fun b => ?_)
    ((denominator_continuous hA x i a hs).eventually_ne (by simp))
  by_cases hb : b = a
  · exact Eventually.of_forall fun _ h => (h hb).elim
  · exact ((energy_continuous hA x i a).continuousAt.eventually_ne
      (by rw [energy_self]; exact hs.ne (Ne.symm hb) :
        energy hA x i a (x i) ≠ levels hA x b)).mono fun _ h _ => h

/-- An identity for the overlap with any one of the original columns. -/
lemma cross (t : ℝ) (b : I) :
    (t - x i) * (vector hA x i a t i * (sampledBasis hA x).entry b i) =
      (energy hA x i a t - levels hA x b) *
        ((sampledBasis hA x).entry b ⬝ᵥ vector hA x i a t) := by
  rw [dotProduct_comm]
  apply rank_one_identity hA x i (sampledBasis hA (update x i t) |>.eigen a)
  rw [update_eq_self]
  exact (sampledBasis hA x).eigen b

variable {hA x i a} {t : ℝ}

lemma Regular.expansion (h : Regular hA x i a t) (j : I) :
    vector hA x i a t j =
      overlap hA x i a t * (sampledBasis hA x).entry a j +
        (t - x i) * vector hA x i a t i * green hA x i a j t := by
  let U := sampledBasis hA x
  have he := congrFun (Frame.reconstruct U.complete (vector hA x i a t)) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [← add_sum_erase _ _ (mem_univ a)] at he
  refine he.symm.trans ?_
  congr 1
  unfold green
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hne := sub_ne_zero.mpr (h.1 b (mem_erase.mp hb).1)
  dsimp only [U]
  field_simp
  linear_combination -(sampledBasis hA x).entry b j * cross hA x i a t b

lemma Regular.at_site (h : Regular hA x i a t) :
    vector hA x i a t i = overlap hA x i a t * amplitude hA x i a t := by
  rw [amplitude, ← mul_div_assoc]
  apply (eq_div_iff h.2).mpr
  rw [denominator]
  linarith only [h.expansion i]

lemma Regular.vector_eq (h : Regular hA x i a t) (j : I) :
    vector hA x i a t j = overlap hA x i a t * chart hA x i a j t := by
  rw [h.expansion j, h.at_site, chart]
  ring

lemma Regular.norm_eq (h : Regular hA x i a t) :
    overlap hA x i a t ^ 2 * squareNorm hA x i a t = 1 := by
  have hv : ∑ j, vector hA x i a t j ^ 2 = 1 := unit hA (update x i t) a
  simpa only [h.vector_eq, mul_pow, ← mul_sum, squareNorm] using hv

theorem Regular.energy_eq (h : Regular hA x i a t) :
    energy hA x i a t = levels hA x a +
      (t - x i) * (amplitude hA x i a t * (sampledBasis hA x).entry a i) := by
  have hn : overlap hA x i a t ≠ 0 := by
    intro hz
    have hh := h.norm_eq
    simp [hz] at hh
  have he := cross hA x i a t a
  rw [h.at_site] at he
  apply mul_right_cancel₀ hn
  unfold overlap at *
  linarith only [he]

theorem Regular.mass_eq (h : Regular hA x i a t) (j : I) :
    vector hA x i a t j ^ 2 = chart hA x i a j t ^ 2 / squareNorm hA x i a t := by
  have hn : squareNorm hA x i a t ≠ 0 := by
    intro hz
    have hh := h.norm_eq
    simp [hz] at hh
  rw [h.vector_eq, mul_pow, eq_div_iff hn, mul_right_comm, h.norm_eq, one_mul]

end Branch

end Mbl.Jacobi
