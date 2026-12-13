import Kpz.Profile.ScatterAuxiliary

/-!
# The scale of rectangular charge fluctuations

The coefficient of the trace form is quadratic in the width of a
large rectangle. When the width is at most N it is bounded by N²/2,
uniformly in the site dimension and the height.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

variable {n d a s : ℕ} {N : ℝ}

lemma exists_site_charge {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hh : Q.IsHermitian) (ht : trace Q = 0) :
    ∃ y : Fin n → ℝ, S.V.act y = Q := by
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hS.2.2 Q hh ht)
  refine ⟨y, ?_⟩
  rw [Rep.act, ← hy]
  simp_rw [Complex.coe_smul]

open RectangleModule

lemma traceFactor_nonneg (hd : 2 ≤ d) (ha : a ≤ d) (s : ℕ) : 0 ≤ traceFactor d a s := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 ≤ (d : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast ha)
  have h' : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  unfold traceFactor
  positivity

lemma traceFactor_le (hd : 2 ≤ d) (ha : a ≤ d) (hs : (s : ℝ) ≤ N) (hN : 1 ≤ N) :
    traceFactor d a s ≤ N ^ 2 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  have h' : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have h : 0 ≤ (d : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast ha)
  have hb : (a : ℝ) * (d - (a : ℝ)) ≤ (d : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((d : ℝ) - 2 * a)]
  have hm : (d : ℝ) + s ≤ (d + (1 : ℝ)) * N := by nlinarith
  rw [traceFactor, div_le_iff₀ (by positivity)]
  calc
    _ = (a : ℝ) * (d - (a : ℝ)) * s * (d + (s : ℝ)) := by ring
    _ ≤ (d : ℝ) ^ 2 / 4 * N * ((d + (1 : ℝ)) * N) := by gcongr
    _ ≤ _ := by
      have h₂ : 0 ≤ ((d : ℝ) - 2) * d * (d + (1 : ℝ)) * N ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') hd₀.le)
          (by positivity)) (sq_nonneg _)
      linarith

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NeZero d]
  (R : RectangleModule ι d a s) (ha : a ≤ d)

include ha

lemma ntr_action_linear (M : Matrix (Fin d) (Fin d) ℂ) :
    ntr (R.action M) = ((a : ℂ) * s / d) * trace M := by
  induction M using Matrix.induction_on' with
  | h_zero => simp [ntr]
  | h_add P Q hp hq => rw [map_add, ntr_add, hp, hq, trace_add, mul_add]
  | h_std_basis j i c =>
    rw [R.action_single, ntr_smul]
    by_cases e : j = i
    · subst j
      rw [trace_single_eq_same, R.ntr_diagonal ha, mul_comm]
    have g := ntr_comm_zero (R.X i j) (R.X i i)
    rw [R.bracket, ite_eq_left rfl, ite_eq_right (Ne.symm e), sub_zero] at g
    rw [trace_single_eq_of_ne j i c e, g, mul_zero, mul_zero]

lemma trace_action_zero {M : Matrix (Fin d) (Fin d) ℂ} (ht : trace M = 0) :
    trace (R.action M) = 0 := by
  have h := R.ntr_action_linear ha M
  rw [ht, mul_zero, ntr] at h
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc)

lemma action_variance (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (ht : trace q = 0)
    (hn : (trace (q * q)).re = d) :
    (tauA (R.action q * R.action q)).re = traceFactor d a s * d := by
  change (ntr (R.action q * R.action q)).re = _
  rw [R.ntr_action ha hd ht, Complex.re_ofReal_mul, hn]

lemma action_variance_le (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (ht : trace q = 0)
    (hn : (trace (q * q)).re = d) (hs : (s : ℝ) ≤ N) (hN : 1 ≤ N) :
    (tauA (R.action q * R.action q)).re ≤ (d : ℝ) / 2 * N ^ 2 := by
  rw [R.action_variance ha hd ht hn, show (d : ℝ) / 2 * N ^ 2 = N ^ 2 / 2 * d by ring]
  exact mul_le_mul_of_nonneg_right (traceFactor_le hd ha hs hN) (by positivity)

end RectangleModule

end Kpz.Profile.Scatter
