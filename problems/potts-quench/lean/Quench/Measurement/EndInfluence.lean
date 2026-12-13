module

public import Quench.Measurement.CyclicWindow
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# How much does the conditional mean see from each end?

A centred insertion between two spatial transfers has no constant-to-constant
part. The two lengths separating that insertion from the endpoints can
therefore be used independently. The estimates apply in the space of
square-integrable kernels with left and right multiplication as transfers.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open MeasureTheory ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {r : ℝ}

/-- A contraction with a stationary projection and one-step mixing on
the complement. Both complementary projections are contractive. -/
structure Mixing (T P : H →L[ℝ] H) (r : ℝ) : Prop where
  bounded : ∀ x, ‖T x‖ ≤ ‖x‖
  projection : ∀ x, ‖P x‖ ≤ ‖x‖
  complement : ∀ x, ‖x - P x‖ ≤ ‖x‖
  preserved : ∀ x, P (T x) = P x
  decay : ∀ x, ‖T x - P x‖ ≤ r * ‖x - P x‖

variable {L P R Q : H →L[ℝ] H}

theorem Mixing.powers (h : Mixing L P r) (n : ℕ) (x : H) : ‖(L^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (h.bounded _).trans ih

theorem Mixing.stationary (h : Mixing L P r) (n : ℕ) (x : H) : P ((L^n) x) = P x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, h.preserved, ih]

theorem Mixing.mixes (h : Mixing L P r) (hr : 0 ≤ r) (n : ℕ) (x : H) :
    ‖(L^n) x - P x‖ ≤ r^n * ‖x‖ := by
  induction n with
  | zero => simpa using h.complement x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ' r, mul_assoc]
    have hd := h.decay ((L^n) x)
    rw [h.stationary] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left ih hr)

theorem two_ends (hl : Mixing L P r) (hr : Mixing R Q r)
    (h : 0 ≤ r) (x : H) (hc : P (Q x) = 0) (i j : ℕ) :
    ‖(L^i) ((R^j) x)‖ ≤ (r^i+r^j) * ‖x‖ := by
  have hp := hl.projection ((R^j) x - Q x)
  rw [map_sub, hc, sub_zero] at hp
  rw [add_mul]
  refine (norm_le_norm_sub_add _ (P ((R^j) x))).trans (add_le_add ?_ (hp.trans
    (hr.mixes h j x)))
  exact (hl.mixes h i _).trans (mul_le_mul_of_nonneg_left (hr.powers j x)
    (pow_nonneg h i))

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {ν : Measure Ω}

/-- The last operator evaluates the kernel in the law of the endpoints
and divides by the unmarked density. -/
theorem bridge_cost (hl : Mixing L P r) (hr : Mixing R Q r) (h : 0 ≤ r)
    (B : H →L[ℝ] Lp ℝ 2 ν) {b d v : ℝ} (hb : ‖B‖ ≤ b) (x : H) (hx : ‖x‖ ≤ d*|v|)
    (hc : P (Q x) = 0) (n j : ℕ)
    {f : Ω → ℝ} (hf : MemLp f 2 ν)
    (he : hf.toLp f = B ((L^j) ((R^(n-1-j)) x))) :
    pair ν f f ≤ ((b*d) * ends n r j * v)^2 := by
  rw [← pair_toLp hf hf, real_inner_self_eq_norm_sq, he]
  have hb' := (norm_nonneg _).trans hb
  have hh := (B.le_opNorm _).trans (mul_le_mul hb
    ((two_ends hl hr h x hc j (n-1-j)).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))) (norm_nonneg _) hb')
  have ht : ‖B ((L ^ j) ((R ^ (n - 1 - j)) x))‖ ≤ b*d * ends n r j * |v| :=
    hh.trans_eq (by unfold ends; ring)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by rw [mul_pow, sq_abs, ← mul_pow])


/-- Summing the two geometric tails costs a constant independent of the
length. This estimate keeps the spatial weight against the input. -/
theorem end_sum {F : ℕ → Ω → ℝ} (n : ℕ) (v : ℕ → ℝ)
    (hr : 0 ≤ r) (h1 : r < 1) {D : ℝ}
    (hf : ∀ i ∈ range n, MemLp (F i) 2 ν)
    (he : ∀ i ∈ range n, pair ν (F i) (F i) ≤ (D * ends n r i * v i)^2) :
    pair ν (∑ i ∈ range n, F i) (∑ i ∈ range n, F i) ≤
       (2/(1-r) * D^2) * ∑ i ∈ range n, ends n r i * v i^2 := by
  let S (x : Ω) := ∑ i ∈ range n, F i x
  have hm : MemLp S 2 ν := memLp_finsetSum _ hf
  have hs : S = ∑ i ∈ range n, F i := by ext x; simp [S]
  have hw i : 0 ≤ ends n r i := by unfold ends; positivity
  let a (i : ℕ) := Real.sqrt (ends n r i)
  let b (i : ℕ) := a i * |D * v i|
  have hab i : a i * b i = |D * ends n r i * v i| := by
    rw [show D * ends n r i * v i = ends n r i * (D * v i) by ring,
      abs_mul, abs_of_nonneg (hw i)]
    unfold b a
    rw [← mul_assoc, Real.mul_self_sqrt (hw _)]
  have hp : pair ν S S ≤ (∑ i ∈ range n, a i * b i)^2 := by
    have hle : pair ν S S ≤ (∑ i ∈ range n, a i * b i) * Real.sqrt (pair ν S S) := by
      conv_lhs => rw [show pair ν S S = _ from pair_sum _ hf hm]
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [hab, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le ((pair_cauchy (hf _ hi) hm).trans
        (mul_le_mul_of_nonneg_right (he _ hi) (pair_nonneg _ _)))
    rcases eq_or_lt_of_le (pair_nonneg ν S) with hz|hz
    · rw [← hz]
      exact sq_nonneg _
    have ht := pow_le_pow_left₀ hz.le hle 2
    rw [mul_pow, Real.sq_sqrt hz.le, sq] at ht
    exact (mul_le_mul_iff_left₀ hz).mp ht
  rw [← hs]
  refine hp.trans ((sum_mul_sq_le_sq_mul_sq _ a b).trans ?_)
  have ha i : a i ^ 2 = ends n r i := Real.sq_sqrt (hw i)
  have hb i : b i ^ 2 = D^2 * (ends n r i * v i^2) := by
    unfold b
    rw [mul_pow, ha, sq_abs, mul_pow]
    ring
  simp only [ha, hb, ← mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (ends_sum hr h1 n)
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)))

theorem conditional_ends [IsFiniteMeasure ν] {F : ℕ → Ω → ℝ} (n : ℕ) (v : ℕ → ℝ)
    (hr : 0 ≤ r) (h1 : r < 1) {D : ℝ}
    (hf : ∀ i ∈ range n, MemLp (F i) 2 ν)
    (he : ∀ i ∈ range n, pair ν ν[F i | m] ν[F i | m] ≤ (D * ends n r i * v i)^2) :
    pair ν ν[∑ i ∈ range n, F i | m] ν[∑ i ∈ range n, F i | m] ≤
       (2/(1-r) * D^2) * ∑ i ∈ range n, ends n r i * v i^2 := by
  have hs := condExp_finsetSum (s := range n) (f := F)
    (fun i hi => (hf i hi).integrable (by norm_num)) m
  refine le_trans (le_of_eq ?_) (end_sum n v hr h1
    (fun i hi => (hf i hi).condExp (m := m) (by norm_num)) he)
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx]

end Quench.Discrimination
end
