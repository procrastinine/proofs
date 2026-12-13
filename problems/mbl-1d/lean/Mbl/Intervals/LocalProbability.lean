module

public import Mbl.Intervals.Tests

/-!
# Failure at prior success on one interval

The enumeration may contain tests with arbitrarily large coding length.
A finite count is needed at each length, but no truncation of the trees
or bound on their total number is required.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : X → MeasurableSpace Ω} {J : Set X}

theorem LocalUpper.countable {A : ℕ → Set Ω} {f : ℕ → ℝ} {b : ℝ}
    (hs : HasSum f b) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, LocalUpper σ P J (A n) (f n)) :
    LocalUpper σ P J (⋃ n, A n) b := by
  intro V hv
  rw [Set.iUnion_inter]
  have hn (n : ℕ) : P (A n ∩ V) ≤ ENNReal.ofReal (f n * P.real V) := by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (h n _ hv)
  have hh := (measure_iUnion_le (fun n => A n ∩ V)).trans (tsum_le_tsum hn)
  have ht := hs.mul_right (P.real V)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hf n)
    measureReal_nonneg) ht.summable,ht.tsum_eq] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (hs.nonneg hf) measureReal_nonneg))

namespace Lists

/-- Data used for the probability estimate on a single support.
The two classes of tests together cost at most twice exp(d B k) at
coding length k. Index n corresponds to positive length n+1. -/
structure Enumeration (σ : X → MeasurableSpace Ω) (P : Measure Ω)
    (J : Set X) (F : Set Ω) (p : Parameters) (W : ℕ) where
  prior : Set Ω
  tests : ℕ → Finset (Test Ω)
  cover : F ⊆ ⋃ n, ⋃ t ∈ tests n, t.failure prior
  count : ∀ n, ((tests n).card : ℝ) ≤ 2 * Real.exp (p.d * p.B * (n+1 : ℝ))
  admissible : ∀ n t, t ∈ tests n → t.Admissible p W (n+1)
  joint : ∀ n t, t ∈ tests n → Joint σ P J prior t.denominator p.β p.L

variable {p : Parameters} {F : Set Ω} {W : ℕ}

lemma cost_step {n : ℕ} {r d H : ℝ} (h : r ≤ 2 * Real.exp (d*(n+1 : ℝ))) :
    r * Real.exp (H - (d+2) * (n+1 : ℝ)) ≤
      Real.exp H * Real.exp (-1) * Real.exp (-1)^n := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  have hh : 2 ≤ Real.exp ((n : ℝ)+1) := by
    linarith [Real.add_one_le_exp ((n : ℝ)+1), Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem Enumeration.layer (e : Enumeration σ P J F p W) (n : ℕ) :
    LocalUpper σ P J (⋃ t ∈ e.tests n, t.failure e.prior)
      (Real.exp (-24*p.T-8*p.B*W) * Real.exp (-1) * Real.exp (-1)^n) := by
  let a := Real.exp ((-24*p.T-8*p.B*W) - (p.d*p.B+2)*((n+1 : ℕ) : ℝ))
  have hh (t : Test Ω) (ht : t ∈ e.tests n) :
      LocalUpper σ P J (t.failure e.prior) a :=
    Test.bound (e.admissible n t ht) (e.joint n t ht)
  refine (LocalUpper.union _ (fun _ => a) hh).mono ?_
  unfold a
  rw [sum_const,nsmul_eq_mul,Nat.cast_succ]
  exact cost_step (e.count n)

/-- The probability at prior success has both the prescribed strong
disorder factor and exponential decay in the root interval length. -/
theorem Enumeration.localprob (e : Enumeration σ P J F p W) :
    LocalUpper σ P J F (Real.exp (-24*p.T-8*p.B*W)) := by
  let a := Real.exp (-24*p.T-8*p.B*W)
  let r := Real.exp (-1)
  have hr : 0 < r := Real.exp_pos _
  have hq : r ≤ 1/2 := by
    unfold r
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hs := (hasSum_geometric_of_lt_one hr.le (by linarith : r < 1)).mul_left (a*r)
  refine ((LocalUpper.countable hs (fun _ => by unfold a; positivity)
    e.layer).restrict e.cover).mono ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-r)]
  linarith

end Lists

end Mbl.Intervals
