import Kpz.Graded.Powers
import Kpz.Fibre.Average

/-!
# Averages of N rows with N² particles

A geometric term and a term proportional to t/N² in the t-th
coefficient give a squared norm of order 1/N for the average.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace

namespace Kpz.Graded

lemma sum_linear_geometric {ρ A B : ℝ} (hρ : ρ ∈ Set.Ico 0 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Ico 1 N, (A * ρ ^ t + B * ((t : ℝ) / (N : ℝ) ^ 2)) ≤
      A / (1 - ρ) + B := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add ?_ ?_
  · have h : ∑ t ∈ Ico 1 N, ρ ^ t ≤ ρ ^ 1 / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ.1 hρ.2
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right
      (by simpa using hρ.2.le) (sub_nonneg.mpr hρ.2.le))) hA
  · refine mul_le_of_le_one_right hB ?_
    calc _ ≤ ∑ _t ∈ Ico 1 N, ((N : ℝ) / (N : ℝ) ^ 2) := by
            refine sum_le_sum fun t ht => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast (mem_Ico.mp ht).2.le
         _ ≤ _ := by
           rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one, ← mul_div_assoc,
             div_le_one (by positivity)]
           nlinarith

variable {d : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd]
  {q : Matrix (Fin d) (Fin d) ℂ}

def meanConst (d : ℕ) (ι : ℝ) := ι + 2 * (2 * ι / (1 - siteRate d) + rowError d ι)

lemma meanConst_pos {ι : ℝ} (hi : 0 < ι) : 0 < meanConst d ι := by
  have hρ := sub_pos.mpr (siteRate_mem (d := d)).2
  have hf := freshFactor_pos (d := d)
  unfold meanConst rowError
  positivity

theorem mean_current (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0)
    (N : ℕ) [Nonempty (Sec odd (N^2))] (h4 : 4 ≤ N^2) (hd : 2 * d ≤ N^2)
    (hf : freshFactor d ≤ (N^2 : ℕ)) (k : ℝ) :
    ‖fibOp (fejer (gate odd (N^2) (N^2 : ℕ)).Trow N) k ((bond odd).xk q k)‖ ^ 2 ≤
      meanConst d ((bond odd).iota q) / N := by
  let G := gate odd (N^2) (N^2 : ℕ)
  let x := (bond odd).xk q k
  let i := (bond odd).iota q
  have hN : 1 ≤ N := by by_contra! h; interval_cases N; norm_num at h4
  have hi : 0 < i := iota_pos hq hH hne h0
  have hB : 0 ≤ rowError d i := by
    have := freshFactor_pos (d := d)
    unfold rowError; positivity
  have hsum : ∑ t ∈ Ico 1 N, ‖⟪x, fibOp (G.Trow ^ t) k x⟫_ℂ‖ ≤
      2 * i / (1 - siteRate d) + rowError d i := by
    refine (sum_le_sum ?_).trans (sum_linear_geometric siteRate_mem (by positivity) hB N hN)
    intro t _
    refine (current_power hq hH h0 hne h4 hd hf k t).trans_eq ?_
    rw [Nat.cast_pow]
  have he := fibOp_fejer_sq G.Trow G.norm_Trow_le k x N hN
  rw [show ‖x‖ ^ 2 = i from (bond odd).norm_xk_sq (bond_conserves hq.block) hH hne k] at he
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_)
  unfold meanConst
  dsimp only [i]
  ring

end Kpz.Graded
