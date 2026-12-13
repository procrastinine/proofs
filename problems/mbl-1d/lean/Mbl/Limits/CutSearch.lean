module

public import Mbl.Limits.CutScale
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Searching for usable cuts at all lengths

For a fixed length l only the conditional failure estimate following
a string of failures is used. Tests at different lengths need not be
independent. A single event controls all searches.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ u : ℝ} {l₀ : ℕ} {s : ℕ → ℕ → Set Ω}

/-- The first n tests of length l all fail. Indexing starts at zero. -/
def miss (s : ℕ → ℕ → Set Ω) (l n : ℕ) := {ω | ∀ j < n, ω ∉ s l j}

/-- The search budget is u l exp(μ l) tests of length l. -/
def search (μ u : ℝ) (l : ℕ) := ⌊u * l * Real.exp (μ*l)⌋₊

/-- At least one length exceeds the search budget. -/
def bad (s : ℕ → ℕ → Set Ω) (μ : ℝ) (l₀ : ℕ) (u : ℝ) : Set Ω :=
  ⋃ n : ℕ, miss s (max l₀ (n+1)) (search μ u (max l₀ (n+1)))

lemma measurable_bad (hs : ∀ l j, MeasurableSet (s l j)) (μ : ℝ) (l₀ : ℕ) (u : ℝ) :
    MeasurableSet (bad s μ l₀ u) := by
  apply MeasurableSet.iUnion
  intro n
  simp only [miss, Set.ofPred_forall, ← Set.compl_ofPred, Set.ofPred_mem_eq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hs _ j).compl

/-- A conditional failure probability at most 1−exp(−μl) gives an
exponential bound in the number of tests without an independence assumption. -/
theorem miss_bound (hfail : ∀ l, l₀ ≤ l → ∀ j, P.real (miss s l (j+1)) ≤
      (1 - Real.exp (-μ*l)) * P.real (miss s l j))
    {l : ℕ} (hl : l₀ ≤ l) (m : ℕ) :
    P.real (miss s l m) ≤ Real.exp (-(m : ℝ) * Real.exp (-μ*l)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one
  | succ m ih =>
    let q := Real.exp (-μ*l)
    have he : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    have hm := hfail l hl m
    refine hm.trans ((mul_le_mul he ih measureReal_nonneg
      (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, Nat.cast_succ]
    unfold q
    congr 1
    ring

theorem search_bound (hμ : 0 < μ)
    (hfail : ∀ l, l₀ ≤ l → ∀ j, P.real (miss s l (j+1)) ≤
      (1 - Real.exp (-μ*l)) * P.real (miss s l j))
    {l : ℕ} (hl : l₀ ≤ l) :
    P.real (miss s l (search μ u l)) ≤ Real.exp (1 - u*l) := by
  have he : Real.exp (-μ*l) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (by positivity))
  have hf : u * l * Real.exp (μ*l) < (search μ u l : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hw := mul_le_mul_of_nonneg_right hf.le (Real.exp_pos (-μ*l)).le
  rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one, ← neg_mul] at hw
  refine (miss_bound hfail hl _).trans (Real.exp_le_exp.mpr ?_)
  linarith

/-- A union bound over the positive lengths is geometric in the budget. -/
theorem bad_bound (hμ : 0 < μ) (hu : 1 ≤ u)
    (hfail : ∀ l, l₀ ≤ l → ∀ j, P.real (miss s l (j+1)) ≤
      (1 - Real.exp (-μ*l)) * P.real (miss s l j)) :
    P.real (bad s μ l₀ u) ≤ Real.exp (1-u) * (1 - Real.exp (-1))⁻¹ := by
  let E (n : ℕ) := miss s (max l₀ (n+1)) (search μ u (max l₀ (n+1)))
  have hq := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
  have hS := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (Real.exp (1-u))
  have hb (n : ℕ) : P.real (E n) ≤ Real.exp (1-u) * Real.exp (-1)^n := by
    refine (search_bound (u := u) hμ hfail (le_max_left _ _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hk : (n : ℝ) + 1 ≤ (max l₀ (n+1) : ℕ) := by exact_mod_cast le_max_right l₀ (n+1)
    linarith [mul_le_mul_of_nonneg_left hk (zero_le_one.trans hu),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
  have hl (n : ℕ) : P (E n) ≤ ENNReal.ofReal (Real.exp (1-u) * Real.exp (-1)^n) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hb n)
  have hh := (measure_iUnion_le E).trans (tsum_le_tsum hl)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hS.summable, hS.tsum_eq] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

omit [MeasurableSpace Ω] in
theorem search_success (hl : 0 < l₀) (hu : 0 ≤ u) {ω : Ω} (h : ω ∉ bad s μ l₀ u)
    (l : ℕ) (hn : l₀ ≤ l) :
    ∃ j : ℕ, ω ∈ s l j ∧ (j+1 : ℝ) * l ≤ u * (l : ℝ)^2 * Real.exp (μ*l) := by
  have he : ω ∉ miss s l (search μ u l) := by
    intro hh
    apply h
    refine Set.mem_iUnion.mpr ⟨l-1,?_⟩
    rw [Nat.sub_add_cancel (hl.trans_le hn), max_eq_right hn]
    exact hh
  unfold miss at he
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at he
  obtain ⟨j,hj,hs⟩ := he
  refine ⟨j,hs,?_⟩
  have hd : (j : ℝ) + 1 ≤ (search μ u l : ℝ) := by exact_mod_cast hj
  have hb : (j : ℝ) + 1 ≤ u * l * Real.exp (μ*l) :=
    hd.trans (Nat.floor_le (by positivity))
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (l : ℝ))).trans_eq (by ring)

end CutScale

end Mbl.Limits
