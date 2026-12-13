module

public import Mbl.Sun.Path

/-!
# Spin memory below the square-root threshold

For coupling second moments bounded by G times α to twice the new
spin index, the expected loss is exponentially small in the position
of the spin, uniformly over every finite horizon and all times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Path

open Matrix MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F : History Ω ι}
variable {N ρ : ℝ} {B w : ℕ → ℝ} {n : ℕ}

/-- Matching the deterministic weights to the costs gives a squared
sum of square roots. -/
theorem memory_sum (p : Path N ρ B n μ F)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) {C : ℝ}
    (hc : ∀ j, rate N ρ B w j ≤ C * (v j)^2) :
    (∫ x, F.peak x ∂μ) ≤ 2 * C * (∑ j ∈ Finset.range (n+1), v j)^2 := by
  have hs : 0 ≤ ∑ j ∈ Finset.range (n+1), v j :=
    Finset.sum_nonneg fun j _ => (hv j).le
  have he : (∑ j ∈ Finset.range (n+1), rate N ρ B w j / v j) ≤
      C * (∑ j ∈ Finset.range (n+1), v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (div_le_iff₀ (hv j)).mpr ?_
    exact (hc j).trans_eq (by ring)
  refine (p.memory hw hl hv).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hs)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

private lemma power_sum {s : ℝ} (hs : 0 < s) (h : s < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, s ^ j) ≤ 1 / (1 - s) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

theorem memory_geometric (p : Path N ρ B n μ F)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    {q C : ℝ} (hq : 0 < q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hc : ∀ j, rate N ρ B w j ≤ C * q^j) :
    (∫ x, F.peak x ∂μ) ≤ 2 * C / (1 - Real.sqrt q)^2 := by
  have hs : 0 < Real.sqrt q := by positivity
  have ht : Real.sqrt q < 1 := by nlinarith [Real.sq_sqrt hq.le]
  have hv (j : ℕ) : 0 < Real.sqrt q ^ j := by positivity
  have he (j : ℕ) : rate N ρ B w j ≤ C * (Real.sqrt q ^ j)^2 := by
    rw [← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt hq.le]
    exact hc j
  refine (p.memory_sum hw hl hv he).trans ?_
  have hm := pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => (hv j).le) (power_sum hs ht (n+1)) 2
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * C)).trans_eq
    (by rw [div_pow, one_pow, mul_one_div])

private lemma rate_geometric {u α q : ℝ} (hu : 0 < u)
    (huq : 2 * u = q) (ha : α^2 = q * u) (b j : ℕ) (G ρ : ℝ) :
    rate (2^b) ρ (fun k => G * (α^(b+(k+1)))^2)
      (fun k => u^(b+(k+1))) j =
      (4 * ρ * (Real.pi * G + 1) * q^(b+1)) * q^j := by
  let m := b + (j+1)
  have he : (α^m)^2 = q^m * u^m := by
    rw [← pow_mul, mul_comm m, pow_mul, ha, mul_pow]
  have hi : 2^b * (2 : ℝ)^(j+1) = 2^m := by rw [← pow_add]
  have hj : (2 : ℝ)^m * u^m = q^m := by rw [← mul_pow, huq]
  have hk : q^m = q^(b+1) * q^j := by
    unfold m
    rw [← pow_add, show b+(j+1) = b+1+j by omega]
  change (4 * Real.pi * ρ / u^m * (G * (α^m)^2) + 4 * (2^b * (2 : ℝ)^(j+1)) *
    (ρ * u^m)) = _
  rw [he, hi, show (4 * (2 : ℝ)^m * (ρ * u^m)) = 4 * ρ * q^m by rw [← hj]; ring]
  rw [hk]
  field_simp


/-- Quantum Sun autocorrelation bound, simultaneous over all earlier
volumes and times. The bath dimension is at most 2^b. The tracked
spin is the one at i = b+1, and the final spin is i+n. -/
theorem quantum_sun_memory {b : ℕ} {α G : ℝ}
    (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (p : Path (2^b) ρ (fun j => G * (α^(b+(j+1)))^2) n μ F) :
    (∫ x, F.peak x ∂μ) ≤
      8 * ρ * (Real.pi * G + 1) * (Real.sqrt 2 * α)^(b+1) /
        (1 - Real.sqrt (Real.sqrt 2 * α))^2 := by
  let q := Real.sqrt 2 * α
  let u := q / 2
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := by
    rw [lt_div_iff₀ (by positivity), mul_comm] at hcrit
    exact hcrit
  have hu : 0 < u := by unfold u; positivity
  have huq : 2 * u = q := by unfold u; ring
  have ha : α^2 = q * u := by
    unfold u q
    rw [show Real.sqrt 2 * α * (Real.sqrt 2 * α / 2) =
      (Real.sqrt 2)^2 * α^2 / 2 by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hw (j : ℕ) : 0 < u^(b+(j+1)) := by positivity
  have hl (j : ℕ) : u^(b+(j+1+1)) ≤ u^(b+(j+1)) :=
    pow_le_pow_of_le_one hu.le (by linarith) (by omega)
  have hC : 0 ≤ 4 * ρ * (Real.pi * G + 1) * q^(b+1) := by positivity
  refine (p.memory_geometric (w := fun j => u^(b+(j+1))) hw hl hq hq1 hC
    (fun j => (rate_geometric hu huq ha b j G ρ).le)).trans_eq ?_
  unfold q
  ring

end Mbl.Sun.Path
