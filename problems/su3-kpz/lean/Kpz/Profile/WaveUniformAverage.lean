module

public import Kpz.Profile.WaveUniformCausal

/-!
# A square-root comparison by finite averaging

Average over one more than the integer part of the optimal number
of translations. The averaged term is controlled by orthogonality
and the difference from the average by the variance of a diagonal
cut. This choice remains valid at zero error.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open Finset
open scoped InnerProductSpace

namespace Segment

variable {V : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Directions

variable (D : Directions E V) {q : ℝ} {k m n : ℕ}

lemma remainder (hV : 0 ≤ V) (hk : (k:ℝ) ≤ n*q) (hq : 0 ≤ q) :
    ‖D.F n - D.U k (D.F n)‖ ≤ 3 * √(V*n*q) := by
  rw [D.U_F]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [D.Q_square k,mul_le_mul_of_nonneg_left hk hV,
    show 0 ≤ V*n*q by positivity]

lemma diagonal (hV : 0 ≤ V) (hq : 0 ≤ q) (hm : n*q ≤ (m:ℝ))
    (h₁ : ‖D.F 1‖^2 = V*q^2) :
    ‖D.accumulate n m‖ ≤ m*√(V*n*q) := by
  refine (D.accumulate_bound _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,D.accumulate_one,h₁,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ V*n*m*q)]

lemma averaged (hV : 0 ≤ V) (hq : 0 ≤ q) (h₁ : ‖D.F 1‖^2 = V*q^2) (n : ℕ) :
    ‖D.F n‖ ≤ 4 * √(V*n*q) := by
  let m := ⌊n*q⌋₊ + 1
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hm' : n*q ≤ (m:ℝ) := by
    unfold m
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  let R := fun k => D.F n - D.U k (D.F n)
  have hr : ‖∑ k ∈ range m, R k‖ ≤ m * (3 * √(V*n*q)) := by
    refine (norm_sum_le _ _).trans ?_
    have he : ∀ k ∈ range m, ‖R k‖ ≤ 3 * √(V*n*q) := by
      intro k hk
      have hk' : k ≤ ⌊n*q⌋₊ := Nat.le_of_lt_succ (mem_range.mp hk)
      exact D.remainder hV ((Nat.cast_le.mpr hk').trans (Nat.floor_le (by positivity))) hq
    simpa only [card_range,nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (range m) (fun k => ‖R k‖) _ he
  have hid : ((m:ℝ) • D.F n) = (∑ k ∈ range m, R k) + D.accumulate n m := by
    simp only [R,Finset.sum_sub_distrib,Finset.sum_const,card_range,accumulate,
      sub_add_cancel,Nat.cast_smul_eq_nsmul]
  apply le_of_mul_le_mul_left _ hm
  rw [← Real.norm_of_nonneg hm.le,← norm_smul,hid,Real.norm_of_nonneg hm.le]
  refine (norm_add_le _ _).trans ?_
  linarith only [hr,D.diagonal hV hq hm' h₁]

/-- The normalized squared error at an integer multiple is bounded
by sixteen times the square root of its one-step value. -/
theorem length (hV : 0 ≤ V) {a : ℝ} (h₁ : ‖D.F 1‖^2 = V*a) (n : ℕ) :
    ‖D.F n‖^2 ≤ (V*n) * (16*√a) := by
  have he : ‖D.F 1‖^2 = V*√a^2 := by
    rcases le_total 0 a with ha|ha
    · rw [Real.sq_sqrt ha,h₁]
    rw [Real.sqrt_eq_zero_of_nonpos ha]
    have hu := mul_nonpos_of_nonneg_of_nonpos hV ha
    linarith only [hu,h₁,sq_nonneg ‖D.F 1‖]
  have h := pow_le_pow_left₀ (norm_nonneg _) (D.averaged hV (Real.sqrt_nonneg _) he n) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h
  linarith only [h]

end Directions

/-- Realization on each observation grid. Each gap is normalized by
the variance budget times the number of mesh intervals. -/
def Realized (e : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (V : ℝ) (D : Directions E V), 0 < V ∧ ∀ n : ℕ, 0 < n →
      ‖D.F n‖^2 = (V*n) * e (n*s)

theorem Realized.multiple {e : ℝ → ℝ} (h : Realized e) (s : ℝ) (hs : 0 < s)
    (m : ℕ) (hm : 0 < m) :
    e (m*s) ≤ 16*√(e s) := by
  obtain ⟨E,i,j,V,D,hV,he⟩ := h s hs
  let _ := i
  let _ := j
  have hz := he 1 (by decide)
  rw [Nat.cast_one,mul_one,one_mul] at hz
  have ht := D.length hV.le hz m
  rw [he m hm] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem Realized.single {e : ℝ → ℝ} (h : Realized e) (s : ℝ) (hs : 0 < s) :
    e s ≤ 4 := by
  obtain ⟨E,i,j,V,D,hV,he⟩ := h s hs
  let _ := i
  let _ := j
  have hz := he 1 (by decide)
  have ha := D.A.variance 1
  have hb := D.B.variance 1
  rw [Nat.cast_one,mul_one,one_mul,Directions.F] at hz
  rw [Nat.cast_one,mul_one] at ha hb
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (D.A.f 1) (D.B.f 1)) 2
  apply le_of_mul_le_mul_left _ hV
  linarith only [hz,ha,hb,ht,sq_nonneg (‖D.A.f 1‖-‖D.B.f 1‖)]

end Segment

end Kpz.Profile.UniformColour.Certificate
