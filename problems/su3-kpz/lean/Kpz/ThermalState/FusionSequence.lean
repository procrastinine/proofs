import Kpz.ThermalState.FusionMass

/-!
# A one-dimensional obstruction to rapid decay of positive curvature
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def inverseSquare (n : ℕ) := ((n:ℝ)+1)⁻¹ ^ 2

lemma inverseSquare_pos (n : ℕ) : 0 < inverseSquare n := by
  unfold inverseSquare; positivity

lemma inverseSquare_zero : Tendsto inverseSquare atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold inverseSquare
  simpa only [Pi.inv_apply,zero_pow (by decide : 2 ≠ 0)]
    using hh.inv_tendsto_atTop.pow 2

lemma second_inverse (n : ℕ) :
    2*inverseSquare (n+1) + 6 * inverseSquare (n+1)^2 ≤
      inverseSquare n + inverseSquare (n+2) := by
  unfold inverseSquare
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- A concave sequence tending to zero lies below zero where concavity starts.
The proof uses the slopes, which are nonincreasing and tend to zero. -/
lemma concave_nonpos {z : ℕ → ℝ} (ht : Tendsto z atTop (𝓝 0)) {N : ℕ}
    (hc : ∀ n, N ≤ n → z n + z (n+2) ≤ 2*z (n+1)) (n : ℕ) (hn : N ≤ n) :
    z n ≤ 0 := by
  have h₀ : Tendsto (fun m => z (m+1) - z m) atTop (𝓝 0) := by
    simpa using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  have hs (m : ℕ) (hm : N ≤ m) : z m ≤ z (m+1) := by
    apply sub_nonneg.mp
    apply le_of_tendsto h₀
    filter_upwards [eventually_ge_atTop m] with l hl
    induction l,hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih => linarith [hc l (hm.trans hl)]
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (hs m (hn.trans hm))

def Recurrence (z : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, z n + z (n+2) ≤ (2+3*inverseSquare (n+1))*z (n+1)

lemma halve {z : ℕ → ℝ} {N : ℕ} {M : ℝ}
    (ht : Tendsto z atTop (𝓝 0)) (hM : 0 ≤ M)
    (hc : ∀ n, N ≤ n → z n + z (n+2) ≤ (2+3*inverseSquare (n+1))*z (n+1))
    (hz : ∀ n, N ≤ n → z n ≤ M * inverseSquare n) :
    ∀ n, N ≤ n → z n ≤ M/2 * inverseSquare n := by
  have ht' : Tendsto (fun n => z n - M/2 * inverseSquare n) atTop (𝓝 0) := by
    simpa using ht.sub (inverseSquare_zero.const_mul (M/2))
  intro n hn
  apply sub_nonpos.mp
  refine concave_nonpos ht' ?_ n hn
  intro i hi
  have h₁ := mul_le_mul_of_nonneg_left (hz (i+1) (by omega)) (inverseSquare_pos (i+1)).le
  have h₂ := mul_le_mul_of_nonneg_left (second_inverse i) hM
  linarith only [h₁,h₂,hc i hi]

lemma Recurrence.slow {z : ℕ → ℝ} (hc : Recurrence z)
    (hp : ∀ n, 0 < z n) {M : ℝ} (hM : 0 ≤ M) :
    ¬ ∀ᶠ n in atTop, z n ≤ M * inverseSquare n := by
  intro hz
  have ht : Tendsto z atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using inverseSquare_zero.const_mul M)
      (.of_forall fun i => (hp i).le) hz
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hc.and hz)
  have hbound (k : ℕ) : ∀ i, N ≤ i → z i ≤ (M*(1/2)^k) * inverseSquare i := by
    induction k with
    | zero => simpa using (show ∀ i, N ≤ i → z i ≤ M * inverseSquare i from
        fun i hi => (hN i hi).2)
    | succ k ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact halve ht (by positivity) (fun i hi => (hN i hi).1) ih
  have hh : Tendsto (fun k : ℕ => M*(1/2)^k * inverseSquare N) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul M).mul_const (inverseSquare N)
  exact (hp N).not_ge (ge_of_tendsto hh (.of_forall fun k => hbound k _ le_rfl))

end Kpz.ThermalState.Fusion
