module

public import Mbl.Localization.AllIntervals

/-!
# The near-optimal weak-hopping exponent

Fix an arbitrary positive exponent loss ε. With the product threshold
g^(ε/16) per site, the volume cost can be absorbed in the hopping
power. Two explicit smallness inequalities suffice, independently of
the volume, site pair and joint field law.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Filter Topology Mbl.Probability Mbl.Jacobi

namespace Extension

variable {M ρ β s ε g : ℝ}

/-- Sufficient smallness of the hopping. Both inequalities involve
positive powers of the hopping when ε, s and β are positive. -/
structure Weak (M ρ β s ε g : ℝ) : Prop where
  one : g ≤ 1
  space : 3 * growth M 1 ^ 4 * g ^ (ε / 2) ≤ 1
  law : 4 * productBase (M + 1) ρ β s * g ^ (ε * s * β / 32) ≤ 1

private theorem coeff_small (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ g : ℝ in 𝓝 0, C * g ^ t ≤ 1 := by
  have h : Continuous (fun g : ℝ => C * g ^ t) :=
    continuous_const.mul (Real.continuous_rpow_const ht.le)
  exact h.continuousAt.tendsto.eventually_le_const (by simp [Real.zero_rpow ht.ne'])

/-- A single positive hopping threshold suffices for every volume. -/
theorem weak_threshold (M ρ : ℝ) (hε : 0 < ε) (hs : 0 < s) (hβ : 0 < β) :
    ∃ g₀ > 0, ∀ g : ℝ, 0 < g → g < g₀ → Weak M ρ β s ε g := by
  have ht : ∀ᶠ g : ℝ in 𝓝 0, Weak M ρ β s ε g := by
    filter_upwards [tendsto_id.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
      coeff_small (3 * growth M 1 ^ 4) (show 0 < ε / 2 by positivity),
      coeff_small (4 * productBase (M + 1) ρ β s) (show 0 < ε * s * β / 32 by positivity)]
      with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨g₀, hp, hg⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨g₀, hp, fun g h h' => hg (by rwa [Real.dist_eq, sub_zero, abs_of_pos h])⟩

theorem Weak.spatial_rate (h : Weak M ρ β s ε g) (hg : 0 < g) :
    3 * remoteRate M (g ^ (ε / 16)) g ≤ g ^ (1 - ε) := by
  have hr : growth M (g ^ (ε / 16)) ^ 4 = growth M 1 ^ 4 / g ^ (ε / 2) := by
    have he : (g ^ (ε / 16)) ^ (8 : ℕ) = g ^ (ε / 2) := by
      rw [← Real.rpow_mul_natCast hg.le]
      congr 1
      norm_num
      ring
    rw [← he]
    simp only [growth, div_one, div_pow, mul_pow, ← pow_mul]
    ring
  have hid : g ^ (1 - ε) * g ^ (ε / 2) * g ^ (ε / 2) = g := by
    rw [← Real.rpow_add hg, ← Real.rpow_add hg, show 1 - ε + ε / 2 + ε / 2 = 1 by ring,
      Real.rpow_one]
  rw [remoteRate, hr, div_mul_eq_mul_div, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hg _)]
  calc
    _ = (3 * growth M 1 ^ 4 * g ^ (ε / 2)) * (g ^ (1 - ε) * g ^ (ε / 2)) := by
      conv_lhs => rw [← hid]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h.space

theorem Weak.failure_rate (h : Weak M ρ β s ε g) (hg : 0 < g) :
    4 * productRate M ρ β s (g ^ (ε / 16)) ≤ g ^ (ε * s * β / 32) := by
  have he : (g ^ (ε / 16)) ^ (s * β) =
      g ^ (ε * s * β / 32) * g ^ (ε * s * β / 32) := by
    rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]
    congr 1
    ring
  rw [productRate, he, ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h.law

/-- The spatial prefactor is absorbed for every nonzero separation. -/
theorem Weak.spatial (h : Weak M ρ β s ε g) (hg : 0 < g) {d : ℕ} (hd : 1 ≤ d) :
    (1 + 2 * g) * remoteRate M (g ^ (ε / 16)) g ^ d ≤ (g ^ (1 - ε)) ^ d := by
  let q := remoteRate M (g ^ (ε / 16)) g
  have hq : 0 ≤ q := by unfold q remoteRate; positivity
  have ht : 1 + 2 * g ≤ 3 ^ d := (show 1 + 2 * g ≤ 3 by linarith [h.one]).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd)
  exact (mul_le_mul_of_nonneg_right ht (pow_nonneg hq _)).trans
    ((mul_pow 3 q d).symm.le.trans (pow_le_pow_left₀ (by positivity) (h.spatial_rate hg) _))

theorem Weak.rate_small (h : Weak M ρ β s ε g) (hg : 0 < g)
    (hε : 0 < ε) (hs : 0 < s) (hβ : 0 < β) :
    productRate M ρ β s (g ^ (ε / 16)) ≤ 1 / 4 := by
  linarith [(h.failure_rate hg).trans (Real.rpow_le_one hg.le h.one (by positivity))]

/-- The geometric sum over all possible cores still has a strictly
positive power of the hopping per unit distance. -/
theorem Weak.probability (h : Weak M ρ β s ε g) (hg : 0 < g) (hM : 0 ≤ M)
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hs : 0 < s) (hsβ : s < β) {d : ℕ} (hd : 1 ≤ d) :
    Bridge.across (productRate M ρ β s (g ^ (ε / 16))) d ≤ (g ^ (ε * s * β / 32)) ^ d := by
  let r := productRate M ρ β s (g ^ (ε / 16))
  have hr : 0 ≤ r := productRate_nonneg hM hρ hsβ (by positivity)
  have hr' : r ≤ 1 / 4 := h.rate_small hg hε hs (hs.trans hsβ)
  have hp : 0 < 1 - r := by linarith
  have hc : (4 : ℝ) ≤ 4 ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hd
  calc
    _ ≤ 4 * r ^ d := by
      change r ^ d / (1 - r) ^ 2 ≤ _
      rw [div_le_iff₀ (by positivity), mul_right_comm]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ ≤ (4 * r) ^ d := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (h.failure_rate hg) _

end Extension

end Mbl.Localization
