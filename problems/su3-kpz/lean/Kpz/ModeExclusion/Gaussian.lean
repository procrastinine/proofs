import Kpz.ModeExclusion.Independent

/-!
# Moments of Gaussian marginals

Differentiate the normal moment generating function once, then use its
first-order equation to obtain the entire moment recursion. In particular
an independent Gaussian summand contributes no fourth cumulant.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
open scoped NNReal

namespace Normal

variable {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) μ)
include h

omit [IsProbabilityMeasure μ] in
theorem finite {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp X p μ :=
  h.memLp (memLp_id_gaussianReal' p hp)

omit [IsProbabilityMeasure μ] in
theorem centered : Centered μ X :=
  ⟨finite h (by norm_num),h.integral_eq.trans integral_id_gaussianReal⟩

private lemma exp_interior (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
  have he : integrableExpSet X μ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => mgf_pos_iff.mp ?_
    rw [mgf_gaussianReal h]
    exact Real.exp_pos _
  rw [he,interior_univ]
  exact Set.mem_univ _

private theorem recurrence (n : ℕ) (t : ℝ) :
    iteratedDeriv (n+1) (mgf X μ) t = (v:ℝ)*t*iteratedDeriv n (mgf X μ) t +
      (v:ℝ)*n*iteratedDeriv (n-1) (mgf X μ) t := by
  have hd (t : ℝ) (j : ℕ) : HasDerivAt (iteratedDeriv j (mgf X μ))
      (iteratedDeriv (j+1) (mgf X μ) t) t := by
    rw [iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_mgf (exp_interior h t) j).hasDerivAt
  induction n generalizing t with
  | zero =>
    simp only [iteratedDeriv_one,iteratedDeriv_zero,Nat.cast_zero,mul_zero,zero_mul,
      add_zero,zero_add,funext (mgf_gaussianReal h)]
    have he := ((((hasDerivAt_id' t).fun_pow 2).const_mul (v:ℝ)).div_const 2).exp
    rw [he.deriv]
    push_cast
    ring
  | succ n ih =>
    have he := ((((hasDerivAt_id' t).const_mul (v:ℝ)).fun_mul (hd t n)).add
      ((hd t (n-1)).const_mul ((v:ℝ)*n))).deriv
    have hi : (n:ℝ)*iteratedDeriv (n-1+1) (mgf X μ) t =
        (n:ℝ)*iteratedDeriv n (mgf X μ) t := by cases n <;> simp
    conv_lhs => rw [iteratedDeriv_succ,funext ih]
    simpa only [Pi.add_def] using he.trans (by
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linear_combination (v:ℝ) * hi)

theorem raw_succ (n : ℕ) :
    raw μ X (n+2) = (v:ℝ)*(n+1:ℕ)*raw μ X n := by
  have he := recurrence h (n+1) 0
  simpa only [iteratedDeriv_mgf_zero (exp_interior h 0),Nat.add_sub_cancel,mul_zero,
    zero_mul,zero_add,Pi.pow_apply,raw] using he

theorem second : raw μ X 2 = v := by
  simpa [raw] using raw_succ h 0

theorem third : raw μ X 3 = 0 := by
  simpa [raw,(centered h).mean] using raw_succ h 1

theorem fourth : raw μ X 4 = 3*(v:ℝ)^2 := by
  rw [raw_succ h 2,second h]
  push_cast
  ring

theorem sixth : raw μ X 6 = 15*(v:ℝ)^3 := by
  rw [raw_succ h 4,fourth h]
  push_cast
  ring

theorem eighth : raw μ X 8 = 105*(v:ℝ)^4 := by
  rw [raw_succ h 6,sixth h]
  push_cast
  ring

theorem cumulant_zero : cumulant μ X = 0 := by
  rw [cumulant,fourth h,second h,sub_self]

end Normal

end Kpz.ModeExclusion
