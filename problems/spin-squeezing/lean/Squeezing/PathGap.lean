module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Comparing the group average to the Dirichlet form of adjacent swaps.
A word of length L changes a vector by at most L times the largest generator
displacement. The explicit permutation words are treated in AdjacentWords.
No assumed spectral bound enters the comparison. -/
namespace Squeezing.PathGap
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def walk (s : ι → E → E) : List ι → E → E
  | [], v => v
  | i :: w, v => s i (walk s w v)

noncomputable def energy (s : ι → E → E) (v : E) : ℝ :=
  (∑ i, ‖s i v - v‖^2)/2

omit [NormedSpace ℝ E] in
theorem word_displacement (s : ι → E → E)
    (iso : ∀ i (x y : E), ‖s i x-s i y‖ = ‖x-y‖)
    (v : E) (w : List ι) :
    ‖walk s w v - v‖ ≤ (w.length : ℝ) * Real.sqrt (2 * energy s v) := by
  have hsingle (i : ι) : ‖s i v - v‖ ≤ Real.sqrt (2 * energy s v) := by
    apply Real.le_sqrt_of_sq_le
    have h := Finset.single_le_sum
      (f := fun j => ‖s j v-v‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    unfold energy
    linarith
  induction w with
  | nil => simp [walk]
  | cons i w ih =>
    calc
      _ ≤ ‖s i (walk s w v)-s i v‖ + ‖s i v-v‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ (w.length : ℝ) * Real.sqrt (2 * energy s v) + Real.sqrt (2 * energy s v) := by
        rw [iso]; exact add_le_add ih (hsingle i)
      _ = _ := by simp; ring

/-- The complement of the orbit average, written as an average of differences. -/
noncomputable def offAverage {G : Type*} [Fintype G] (u : G → E → E) (v : E) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, (v-u g v)

theorem offAverage_eq {G : Type*} [Fintype G] [Nonempty G] (u : G → E → E) (v : E) :
    offAverage u v = v - (Fintype.card G : ℝ)⁻¹ • ∑ g, u g v := by
  classical
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [offAverage, Finset.sum_sub_distrib, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, hn]

/-- If every permutation has a word of length ≤N², the spectral gap in the
form sense is ≥1/(2N⁴). The squared averaged displacement is ‖(I−P)v‖². -/
theorem path_gap {G : Type*} [Fintype G] [Nonempty G] (N : ℝ) (hN : 0 < N)
    (s : ι → E → E) (iso : ∀ i (x y : E), ‖s i x-s i y‖ = ‖x-y‖)
    (u : G → E → E) (v : E)
    (hword : ∀ g, ∃ w : List ι, u g v = walk s w v ∧ (w.length : ℝ) ≤ N^2) :
    ‖offAverage u v‖^2 / (2*N^4) ≤ energy s v := by
  let B := Real.sqrt (2 * energy s v)
  have he : 0 ≤ 2 * energy s v := by unfold energy; positivity
  have hb : B^2 = 2 * energy s v := Real.sq_sqrt he
  have hpt (g : G) : ‖v-u g v‖ ≤ N^2 * B := by
    obtain ⟨w,hw,hl⟩ := hword g
    rw [norm_sub_rev,hw]
    exact (word_displacement s iso v w).trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hav : ‖offAverage u v‖ ≤ N^2 * B := by
    unfold offAverage
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    calc
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g, ‖v-u g v‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, (N^2*B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => hpt g)) (inv_nonneg.mpr hn.le)
      _ = _ := by simp [hn.ne', ← mul_assoc]
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg N) (Real.sqrt_nonneg _))).2 hav
  rw [mul_pow, hb] at hs
  apply (div_le_iff₀ (by positivity : 0 < 2*N^4)).2
  nlinarith only [hs]

end Squeezing.PathGap
