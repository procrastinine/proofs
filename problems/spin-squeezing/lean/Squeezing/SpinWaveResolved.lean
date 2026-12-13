module

public import Squeezing.SpinWaveDelays

@[expose] public section

/-!
# A test for uniform squeezing against the spectrum of the static tilt
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology


variable {ι : Type} [Fintype ι] (f ω : ι → ℝ)

/-- Squared norm of the part of the tilt left after the wave propagation. -/
def remaining (t : ℝ) := ∑ i, f i ^ 2 * sinc (t * ω i) ^ 2

/-- Energy of the spatial profile tested against the static resolvent. -/
def slow (t : ℝ) := ∑ i, f i ^ 2 * resolvent (t * ω i)

theorem remaining_nonneg (t : ℝ) : 0 ≤ remaining f ω t :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem slow_nonneg (t : ℝ) : 0 ≤ slow f ω t :=
  Finset.sum_nonneg fun _ _ => by unfold resolvent; positivity

theorem remaining_upper {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    remaining f ω u ≤ 2 * slow f ω t := by
  rw [remaining,slow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (upper _).trans
  have ha : (t*ω i)^2 ≤ (u*ω i)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (sq_nonneg _)
  unfold resolvent
  gcongr

theorem slow_bound (t : ℝ) :
    slow f ω t ^ 2 ≤ 33554432 * (∑ i, f i^2) *
      (remaining f ω t + remaining f ω (√2*t)) := by
  let g i := f i * resolvent (t*ω i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
  have e : slow f ω t = ∑ i, f i * g i := by
    simp only [slow, g, ← mul_assoc, sq]
  rw [e,mul_assoc]
  apply h.trans
  rw [mul_left_comm (33554432:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [remaining, remaining, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp [g]
  rw [mul_pow,←mul_add,mul_left_comm (33554432:ℝ),mul_assoc (√2)]
  exact mul_le_mul_of_nonneg_left (two_times _) (sq_nonneg _)

section Sequences
variable {I : ℕ → Type} [∀ i, Fintype (I i)]
variable (x y : ∀ i, I i → ℝ) (T : ℕ → ℝ)

theorem uniform_of_slow
    (ht : ∀ᶠ i in atTop, 0 ≤ T i)
    (h : Tendsto (fun i => slow (x i) (y i) (T i)) atTop (𝓝 0))
    (t : ℕ → ℝ) (h' : ∀ᶠ i in atTop, T i ≤ t i) :
    Tendsto (fun i => remaining (x i) (y i) (t i)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => remaining_nonneg _ _ _) ?_
    (show Tendsto (fun i => 2 * slow (x i) (y i) (T i)) atTop (𝓝 0) by
      simpa using h.const_mul 2)
  filter_upwards [ht,h'] with i hi hi'
  exact remaining_upper _ _ hi hi'

theorem of_two {C : ℝ} (hc : ∀ᶠ i in atTop, ∑ j, (x i j)^2 ≤ C)
    (h : Tendsto (fun i => remaining (x i) (y i) (T i)) atTop (𝓝 0))
    (h' : Tendsto (fun i => remaining (x i) (y i) (√2*T i)) atTop (𝓝 0)) :
    Tendsto (fun i => slow (x i) (y i) (T i)) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => slow (x i) (y i) (T i)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_
      (show Tendsto (fun i => 33554432 * C * (remaining (x i) (y i) (T i) +
        remaining (x i) (y i) (√2*T i))) atTop (𝓝 0) by
        simpa using (h.add h').const_mul (33554432 * C))
    filter_upwards [hc] with i hi
    exact (slow_bound (x i) (y i) (T i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by norm_num))
      (add_nonneg (remaining_nonneg _ _ _) (remaining_nonneg _ _ _)))
  simpa [Real.sqrt_sq (slow_nonneg _ _ _)] using hs.sqrt

theorem two_iff {C : ℝ} (hc : ∀ᶠ i in atTop, ∑ j, (x i j)^2 ≤ C)
    (ht : ∀ᶠ i in atTop, 0 ≤ T i) :
    Tendsto (fun i => slow (x i) (y i) (T i)) atTop (𝓝 0) ↔
      Tendsto (fun i => remaining (x i) (y i) (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => remaining (x i) (y i) (√2*T i)) atTop (𝓝 0) := by
  constructor
  · intro h
    have ha : 1 ≤ √2 := by nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    refine ⟨uniform_of_slow x y T ht h _ (Eventually.of_forall fun _ => le_rfl),
       uniform_of_slow x y T ht h (fun i => √2*T i) ?_⟩
    filter_upwards [ht] with i hi
    exact le_mul_of_one_le_left hi ha
  · exact fun h => of_two x y T hc h.1 h.2

end Sequences

end Squeezing.SpinWave
