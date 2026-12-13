module

public import Monitored.Differences

/-!
# Uniform control of the second differences

A piecewise linear function with one corner has two choices of
supporting slope at the corner. The binomial integration by parts
formula gives two adjacent point masses as bounds. Their weighted
sum is a point mass for one fewer trial, even in the tails.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {p : ℝ} {n j : ℕ} {P : Dist}

theorem corner (μ : ℝ) (k : ℕ) {r : ℕ} (hr : j ≤ r) (hr' : r ≤ j+1) :
    hinge j k ≤ max (μ - (j+1:ℝ)) 0 +
      ((k:ℝ) - μ) * above r k := by
  by_cases h : r < k
  · have hk : (j:ℝ)+1 ≤ k := by exact_mod_cast (lt_of_le_of_lt hr h)
    rw [hinge, max_eq_left (by linarith), above, flag_true h, mul_one]
    linarith [le_max_left (μ - (j+1:ℝ)) 0]
  · have hk : (k:ℝ) ≤ j+1 := by exact_mod_cast (le_of_not_gt h).trans hr'
    rw [hinge, max_eq_right (by linarith), above, flag_false h, mul_zero, add_zero]
    exact le_max_right _ _

theorem bin_corner (hp : 0 ≤ p) (hp' : p ≤ 1) {r : ℕ} (hr : j ≤ r) (hr' : r ≤ j+1) :
    bin p (n+1) (hinge j) - max ((n+1:ℝ)*p - (j+1:ℝ)) 0 ≤
    (n+1:ℝ)*p*(1-p)*bin p n (point r) := by
  have h := bin_law hp hp' (n+1)
  have he := bin_stein p n (above r)
  rw [diff_above] at he
  rw [← he, sub_le_iff_le_add', ← smul_eq_mul (a := (n+1:ℝ)*p), ← map_smul, ← map_sub,
    ← h.const (max _ _), ← map_add]
  apply h.mono
  intro k _
  simpa [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, value, sub_mul] using
    corner ((n+1:ℝ)*p) k hr hr'

theorem adjacent (p : ℝ) (n j : ℕ) :
    (n+1-(j:ℝ)) * bin p (n+1) (point j) + (j+1:ℝ) * bin p (n+1) (point (j+1)) =
      (n+1:ℝ) * bin p n (point j) := by
  have h₁ := bin_failure p n (point j)
  have h₂ := bin_success p n (point (j+1))
  have he₁ : (fun k : ℕ => (n+1-(k:ℝ)) * point j k) = (n+1-(j:ℝ)) • point j := by
    ext k
    by_cases h : k = j <;> simp [point, h]
  have he₂ : value * point (j+1) = (j+1:ℝ) • point (j+1) := by
    ext k
    by_cases h : k = j+1 <;> simp [value, point, h]
  have he₃ : shift (point (j+1)) = point j := by ext; simp [shift, point]
  rw [he₁, map_smul, smul_eq_mul] at h₁
  rw [he₂, map_smul, smul_eq_mul, he₃] at h₂
  rw [h₁, h₂]
  ring

def deficit (n : ℕ) (p : ℝ) (P : Dist) (j : ℕ) :=
  bin p n (hinge j) - P (hinge j)

theorem Concentrated.deficit_bounds (h : Concentrated (n+2) p P) (hj : j ≤ n) :
    0 ≤ deficit (n+2) p P j ∧
    deficit (n+2) p P j ≤ (n+1:ℝ)*p*(1-p)*bin p n (point j) := by
  refine ⟨sub_nonneg.mpr (h.convex _ (convex_hinge _ _)), ?_⟩
  have hl := h.hinge_lower j
  rw [h.mean] at hl
  have upper (r : ℕ) (hr : j ≤ r) (hr' : r ≤ j+1) :
      deficit (n+2) p P j ≤ (n+2:ℝ)*p*(1-p)*bin p (n+1) (point r) := by
    have hh := bin_corner (n := n+1) h.nonneg h.le_one hr hr'
    push_cast at hh hl
    rw [show (n:ℝ)+1+1 = n+2 by ring] at hh
    exact (sub_le_sub_left hl _).trans hh
  have h₁ := upper j le_rfl (by omega)
  have h₂ := upper (j+1) (by omega) le_rfl
  have hn : 0 ≤ n+1-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj.trans (Nat.le_succ _))
  have hu := add_le_add (mul_le_mul_of_nonneg_left h₁ hn)
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (j:ℝ)+1))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+2)
  nlinarith only [hu, congrArg (fun x : ℝ => ((n:ℝ)+2)*p*(1-p)*x) (adjacent p n j)]

theorem Concentrated.expansion (h : Concentrated (n+2) p P) (f : ℕ → ℝ) :
    bin p (n+2) f - P f =
      ∑ j ∈ range (n+1), diff (diff f) j * deficit (n+2) p P j :=
  (bin_law h.nonneg h.le_one _).second h.toLaw ((bin_mean _ _).trans h.mean.symm) f

/-- Each coefficient is a density with respect to the law of
the independent count off two nominated bonds. -/
def densityLoss (n : ℕ) (p : ℝ) (P : Dist) (j : ℕ) :=
  deficit (n+2) p P j / ((n+1:ℝ)*(n+2:ℝ)*bin p n (point j))

theorem Concentrated.loss (h : Concentrated (n+2) p P) (hj : j ≤ n) :
    let x := densityLoss n p P j
    0 ≤ x ∧ x ≤ p*(1-p)/(n+2:ℝ) ∧
    deficit (n+2) p P j = (n+1:ℝ)*(n+2:ℝ)*bin p n (point j)*x := by
  have h₁ := h.deficit_bounds hj
  have hp := h.nonneg
  have hp' := sub_nonneg.mpr h.le_one
  have hb : 0 ≤ bin p n (point j) :=
    (bin_law hp h.le_one n).pos _ (fun _ _ => flag_nonneg _)
  unfold densityLoss
  refine ⟨div_nonneg h₁.1 (by positivity), ?_⟩
  rcases eq_or_lt_of_le hb with h0 | hpos
  · rw [← h0, mul_zero, div_zero, mul_zero]
    rw [← h0] at h₁
    exact ⟨by positivity, by linarith⟩
  · constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h₁.2 (by positivity : 0 ≤ (n:ℝ)+2)]
    · rw [mul_div_cancel₀ _ (by positivity)]

end Monitored.Row
