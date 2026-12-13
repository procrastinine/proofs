module

public import Mbl.Retention.Cuts
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Retaining a block polarization

Each block has the same second moment at the two measurement times.
On an event where its polarization changes little, the square of the
two-time average is close to the initial square. Summing first over
disjoint blocks only requires the initial square average to concentrate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace Mbl.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k n : ℕ} {M D K : ℝ}

/-- The sum of the initial squares, centered at its mean k n. -/
def fluctuation (n : ℕ) (Y : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, ((Y j ω)^2 - n)

private lemma mean_abs_le {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hi : Integrable f μ) (hi2 : Integrable (fun ω => f ω ^ 2) μ)
    (hm : ∫ ω, f ω ^ 2 ∂μ ≤ c ^ 2) :
    ∫ ω, |f ω| ∂μ ≤ c := by
  let a := ∫ ω, |f ω| ∂μ
  have h : ∫ ω, (2*a) * |f ω| ∂μ ≤ ∫ ω, f ω ^ 2 + a ^ 2 ∂μ := by
    refine integral_mono (hi.abs.const_mul (2*a)) (hi2.add (integrable_const _)) ?_
    intro ω
    change 2*a*|f ω| ≤ f ω ^ 2 + a ^ 2
    nlinarith [sq_nonneg (|f ω| - a), sq_abs (f ω)]
  rw [integral_const_mul, integral_add hi2 (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 2*a*a ≤ _ at h
  exact le_of_sq_le_sq (show a^2 ≤ c^2 by linarith) hc

private def cost (K : ℝ) (y z : ℝ) : ℝ := (y + z)^2 / 4 + 2*K*|y|

private lemma square_le_cost {y z : ℝ} (h : |z-y| ≤ 2*K) :
    y^2 ≤ cost K y z := by
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg y)
  rw [← abs_mul] at h1
  unfold cost
  nlinarith [neg_le_abs (y * (z-y)), sq_nonneg (z-y)]

private lemma cost_mean {y z : Ω → ℝ} (hK : 0 ≤ K)
    (hy : MemLp y 2 μ) (hz : MemLp z 2 μ)
    (hy2 : ∫ ω, (y ω)^2 ∂μ = n)
    (hz2 : ∫ ω, (z ω)^2 ∂μ = n)
    (hm : ∫ ω, y ω * z ω ∂μ ≤ (n : ℝ)^2 * M) :
    Integrable (fun ω => cost K (y ω) (z ω)) μ ∧
    ∫ ω, cost K (y ω) (z ω) ∂μ ≤
        (n : ℝ) * (1 + n*M) / 2 + 2*K*√(n : ℝ) := by
  have hya : Integrable y μ := hy.integrable (by norm_num)
  have htr : Integrable (fun ω => (y ω + z ω)^2) μ := (hy.add hz).integrable_sq
  have hlast := hya.abs.const_mul (2*K)
  refine ⟨(htr.div_const 4).add hlast, ?_⟩
  have hyz : Integrable (fun ω => y ω * z ω) μ := hy.integrable_mul hz
  have hlin := mean_abs_le (Real.sqrt_nonneg (n : ℝ)) hya hy.integrable_sq
    (by rw [hy2, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)])
  have hs : (∫ ω, (y ω + z ω)^2 ∂μ) =
      (n : ℝ) + n + 2 * ∫ ω, y ω * z ω ∂μ := by
    simp_rw [show ∀ ω, (y ω + z ω)^2 =
      y ω ^ 2 + z ω ^ 2 + 2 * (y ω * z ω) from fun ω => by ring]
    have ha : Integrable (fun ω => y ω ^ 2 + z ω ^ 2) μ :=
      hy.integrable_sq.add hz.integrable_sq
    rw [integral_add ha (hyz.const_mul 2),
      integral_add hy.integrable_sq hz.integrable_sq, integral_const_mul, hy2, hz2]
  unfold cost
  rw [integral_add (htr.div_const 4) hlast, integral_div, hs, integral_const_mul]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left hlin (by positivity))

private lemma normalize (hk : 0 < k) (hn : 0 < n) :
    (D * √(k : ℝ) * n +
      k * ((n : ℝ) * (1 + n*M) / 2 + 2*K*√(n : ℝ))) =
      ((k : ℝ)*n) * ((1 + n*M) / 2 + D / √(k : ℝ) + 2*K / √(n : ℝ)) := by
  have hs (j : ℕ) (hj : 0 < j) : (j : ℝ) / √(j : ℝ) = √(j : ℝ) := by
    rw [div_eq_iff (by positivity : √(j : ℝ) ≠ 0), ← sq]
    exact (Real.sq_sqrt (by positivity)).symm
  calc
    _ = (k : ℝ)*n * ((1 + n*M)/2) +
        D*n*((k : ℝ)/√(k : ℝ)) + 2*K*k*((n : ℝ)/√(n : ℝ)) := by
      rw [hs k hk, hs n hn]
      ring
    _ = _ := by ring

/-- A measurable event on which every block changes by at most 2 K.
The expectation of YⱼY′ⱼ is a triangular time correlation in the application. -/
theorem small_changes {Y Y' : Fin k → Ω → ℝ} {A : Set Ω}
    (hk : 0 < k) (hn : 0 < n) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hA : MeasurableSet A)
    (hsmall : ∀ᵐ ω ∂μ, ω ∈ A → ∀ j, |Y' j ω - Y j ω| ≤ 2*K)
    (hy : ∀ j, MemLp (Y j) 2 μ) (hz : ∀ j, MemLp (Y' j) 2 μ)
    (hy2 : ∀ j, ∫ ω, (Y j ω)^2 ∂μ = n)
    (hz2 : ∀ j, ∫ ω, (Y' j ω)^2 ∂μ = n)
    (hc : ∀ j, ∫ ω, Y j ω * Y' j ω ∂μ ≤ (n : ℝ)^2*M)
    (hfi : Integrable (fun ω => (fluctuation n Y ω)^2) μ)
    (hv : ∫ ω, (fluctuation n Y ω)^2 ∂μ ≤ D^2*k*(n : ℝ)^2) :
    μ.real A ≤ (1 + n*M) / 2 + D / √(k : ℝ) + 2*K / √(n : ℝ) := by
  have hf : Integrable (fluctuation n Y) μ := integrable_finsetSum univ fun j _ =>
    (hy j).integrable_sq.sub (integrable_const (n : ℝ))
  have hf' := mean_abs_le (show 0 ≤ D*√(k : ℝ)*n by positivity) hf hfi (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hv)
  have hcost (j : Fin k) := cost_mean hK (hy j) (hz j) (hy2 j) (hz2 j) (hc j)
  let F (j : Fin k) (ω : Ω) := cost K (Y j ω) (Y' j ω)
  have hi (j : Fin k) (_ : j ∈ univ) : Integrable (F j) μ := (hcost j).1
  have he : (∫ ω, ((k : ℝ)*n) * A.indicator 1 ω ∂μ) ≤
      ∫ ω, |fluctuation n Y ω| + ∑ j, F j ω ∂μ := by
    refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator hA).const_mul _)
      (hf.abs.add (integrable_finsetSum univ hi)) ?_
    filter_upwards [hsmall] with ω hω
    by_cases ha : ω ∈ A
    · rw [Set.indicator_of_mem ha]
      simp only [Pi.one_apply, mul_one]
      have hj : ∑ j, (Y j ω)^2 ≤ ∑ j, F j ω :=
        sum_le_sum fun j _ => square_le_cost (hω ha j)
      have hv' := neg_le_abs (fluctuation n Y ω)
      simp only [fluctuation, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hv' ⊢
      linarith
    · rw [Set.indicator_of_notMem ha, mul_zero]
      exact add_nonneg (abs_nonneg _) (sum_nonneg fun j _ => by unfold F cost; positivity)
  rw [integral_const_mul, integral_indicator_one hA,
    integral_add hf.abs (integrable_finsetSum univ hi), integral_finsetSum univ hi] at he
  refine (mul_le_mul_iff_right₀ (show 0 < (k : ℝ)*n by positivity)).mp ?_
  rw [← normalize hk hn]
  refine he.trans (add_le_add hf' ?_)
  refine (sum_le_sum (fun j _ => (hcost j).2)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Mbl.Retention
