import Kpz.Profile.ScatterUniformCells

/-!
# A common integrable majorant for the two signed weights

The loose square tail is useful for sampling on the whole real line.
The sharper powers in the separate Green estimates are retained for
estimates with a frequency cutoff.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

def tail (v : ℝ) := 1 / (1 + |v|) ^ 2

lemma tail_pos (v : ℝ) : 0 < tail v := by unfold tail; positivity

lemma tail_le (v : ℝ) : tail v ≤ 1 := by
  unfold tail
  exact (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg v)))).trans_eq (one_div_one)

lemma measurable_tail : Measurable tail := by unfold tail; fun_prop

def slab (ε : ℝ) := Icc (ε / 2) (3 * ε)

def scaleBound (B ε x t : ℝ) := 4 * B * ((1 + |x| + |t|) / ε) ^ 6

def envelope (B ε x t r v : ℝ) :=
  (slab ε).indicator (fun _ => scaleBound B ε x t * tail v) r

variable {ε N r B : ℝ} {j : Fin 2}

lemma in_slab (hn : 0 < N) (hm : 4 ≤ ε * N) (hr : r ∈ band ε N) : r ∈ slab ε := by
  have h : 2 / N ≤ ε / 2 := (div_le_iff₀ hn).mpr (by linarith)
  constructor <;> linarith [hr.1, hr.2, show 0 < 2 / N by positivity]

lemma slab_bounds (he : 0 < ε) (hu : ε < 1/4) (hr : r ∈ slab ε) :
    0 < r ∧ r ≤ 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩

lemma scaleBound_nonneg (hb : 1 ≤ B) (ε x t : ℝ) : 0 ≤ scaleBound B ε x t := by
  unfold scaleBound
  positivity

lemma envelope_nonneg (hb : 1 ≤ B) (ε x t r v : ℝ) : 0 ≤ envelope B ε x t r v :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (scaleBound_nonneg hb ε x t) (tail_pos v).le) _

lemma tail_power (he : 0 < ε) (hu : ε < 1/4) (j : Fin 2) (v : ℝ) :
    ε ^ 5 * (1 + |v|) ^ 2 ≤ (ε + |v|) ^ (4 + j.val) := by
  have hg : ε * (1 + |v|) ≤ ε + |v| := by nlinarith [abs_nonneg v]
  calc
    _ ≤ ε ^ (4 + j.val) * (1 + |v|) ^ (4 + j.val) :=
      mul_le_mul (pow_le_pow_of_le_one he.le (by linarith) (by omega))
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg v)) (by omega))
        (by positivity) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; gcongr

lemma tail_div {A : ℝ} (ha : 0 ≤ A) (he : 0 < ε) (hu : ε < 1/4) (j : Fin 2) (v : ℝ) :
    A / (ε + |v|) ^ (4 + j.val) ≤ A / ε ^ 5 * tail v := by
  rw [tail, div_mul_div_comm, mul_one]
  exact div_le_div_of_nonneg_left ha (by positivity) (tail_power he hu j v)

lemma majorize (hb : 1 ≤ B) (he : 0 < ε) (x t v : ℝ) :
    (|x| + |t|) * (4 * B / ε ^ 6 * tail v) ≤ scaleBound B ε x t * tail v := by
  have h : |x| + |t| ≤ (1 + |x| + |t|) ^ 6 := by
    have h₁ : 1 ≤ 1 + |x| + |t| := by linarith [abs_nonneg x, abs_nonneg t]
    exact (show |x| + |t| ≤ (1 + |x| + |t|) ^ 1 by rw [pow_one]; linarith).trans
      (pow_le_pow_right₀ h₁ (by decide))
  calc
    _ ≤ (1 + |x| + |t|) ^ 6 * (4 * B / ε ^ 6 * tail v) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg (by positivity) (tail_pos v).le)
    _ = _ := by rw [scaleBound, div_pow]; ring

lemma combination {a b D : ℝ} (x t : ℝ) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |x * a + t * b| ≤ (|x| + |t|) * D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  gcongr

end Kpz.Profile.Scatter.Cell
