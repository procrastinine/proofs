import Kpz.Graded.RowCurrent
import Kpz.LaxFamily.OneRow
import Kpz.Setting.OpenChain

/-!
# Powers of the graded row on the local current

The normalized spin current on either of the overlapping bonds has
an error of at most 12/s per iteration. The rest of the Fourier sum
is bounded by the transfer to a fresh register.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.Graded

variable {d L : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd]
  {s : ℕ} [Nonempty (Sec odd s)] {q : Matrix (Fin d) (Fin d) ℂ}

lemma power_error {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)
    {Y : Matrix (Cfg d L) (Cfg d L) ℂ} {c : ℂ} {ρ e : ℝ} (hc : ‖c‖ ≤ ρ) (hρ : ρ ≤ 1)
    (he : nrmA (G.TcU Y - c • Y) ≤ e) (t : ℕ) :
    nrmA ((G.TcU)^[t] Y) ≤ ρ ^ t * nrmA Y + t * e := by
  have hρ0 := (norm_nonneg _).trans hc
  have he0 : 0 ≤ e := (Real.sqrt_nonneg _).trans he
  induction t with
  | zero => simp
  | succ t ih =>
    have h : nrmA ((G.TcU)^[t] (G.TcU Y) - c • ((G.TcU)^[t] Y)) ≤ e := by
      rw [← Gate.TcU_pow, ← Gate.TcU_pow, ← Gate.TcU_smul]
      change nrmA ((G.pow t).TcUL _ - (G.pow t).TcUL _) ≤ _
      rw [← map_sub]
      exact ((G.pow t).nrmA_TcU_le _).trans he
    rw [Function.iterate_succ_apply]
    have he' (M N : Matrix (Cfg d L) (Cfg d L) ℂ) :
        nrmA M ≤ nrmA (M - c • N) + ‖c‖ * nrmA N := by
      rw [nrmA_eq, nrmA_eq, nrmA_eq, ← mul_div_assoc, ← add_div, ← hn_smul]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact (hn_add_le (M - c • N) (c • N)).trans' (by rw [sub_add_cancel])
    refine (he' _ _).trans ((add_le_add h (mul_le_mul hc ih (Real.sqrt_nonneg _) hρ0)).trans ?_)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right hρ (show 0 ≤ (t : ℝ) * e by positivity)]

lemma nrmA_loc (hH : qᴴ = q) (i : Fin L) : nrmA (loc i q) = Real.sqrt (chi q) := by
  rw [← norm_emb (0 : ℤ), emb_loc]
  have h : ∀ x : ℤ, ‖qv q x‖ ^ 2 = chi q := fun x => by
    rw [@norm_sq_eq_re_inner ℂ, inner_qv_qv_self hH]; rfl
  rw [← h (0 + ((i : ℕ) : ℤ)), Real.sqrt_sq (norm_nonneg _)]

lemma current_error_normalized (hq : Block odd q) (hH : qᴴ = q) (hne : q ≠ 0)
    (hs : 1 ≤ s) {c : ℂ} (he : siteMap (gate odd s s) q = c • q)
    {o : ℕ} (hL : o + 2 ≤ L) (ho : o ≤ 1) (b : ℤ) :
    let J := (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • padL d b L o 2 ((bond odd).jcur2 q)
    nrmA ((gate odd s s).TcU J - c • J) ≤ (12 / s : ℝ) := by
  have hχ := Real.sqrt_pos.mpr (chi_pos hH hne)
  have hu := row_current_error hq hs he hL ho b
  have hn := nrmA_loc hH (⟨0, by omega⟩ : Fin L)
  rw [nrmA_eq] at hn
  dsimp only
  rw [Gate.TcU_smul, smul_comm c, ← smul_sub, nrmA_eq, hn_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hχ.le, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _))
    (inv_nonneg.mpr hχ.le)).trans_eq ?_
  rw [mul_div_assoc, hn, mul_left_comm, inv_mul_cancel₀ hχ.ne', mul_one]

theorem current_near (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0)
    (hs : 4 ≤ s) (hd : 2 * d ≤ s) (t j : ℕ) (hj : j ≤ 1) :
    let η := bond odd
    let G := gate odd s s
    ‖⟪Sh (-1) (η.xv q), (G.Trow ^ t) (Sh ((j : ℤ) - 1) (η.xv q))⟫_ℂ‖ ≤
      η.iota q * siteRate d ^ t + Real.sqrt (η.iota q) * (t * (12 / s : ℝ)) := by
  obtain ⟨c, hc, he⟩ := site_gap hs hd hq hH h0 hne
  refine near_current_of_iter (gate odd s s) (bond odd) hH hne t j ?_
  dsimp only
  rw [toMat_Sh_bond_xv _ _ _ (o := j) (by push_cast; ring)]
  exact power_error _ hc (siteRate_mem (d := d)).2.le
    (current_error_normalized hq.block hH hne (by omega) he (by omega) hj _) t

def rowError (d : ℕ) (ι : ℝ) := 24 * Real.sqrt ι + 2 * freshFactor d * ι

theorem current_power (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0)
    (hs : 4 ≤ s) (hd : 2 * d ≤ s) (hf : freshFactor d ≤ s) (k : ℝ)
    (t : ℕ) :
    let η := bond odd
    let G := gate odd s s
    ‖⟪η.xk q k, (Fibre.fibOp (G.Trow ^ t) k) (η.xk q k)⟫_ℂ‖ ≤
      2 * η.iota q * siteRate d ^ t + rowError d (η.iota q) * (t / (s : ℝ)) := by
  let p := freshFactor d / (s : ℝ)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hp : 0 ≤ p := div_nonneg freshFactor_pos.le hs'.le
  have hp1 : p ≤ 1 := (div_le_one hs').mpr hf
  have hfresh := gate_fresh odd s (by omega)
  have hfresh' := (gate odd s s).pow_fresh hp hp1 hfresh.1 hfresh.2 t
  have ha : 0 ≤ 1 - (1 - p) ^ t :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have ht : 1 - (1 - p) ^ t ≤ t * p := by
    rw [sub_eq_add_neg 1 p]
    linarith [one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) t]
  have hi := iota_pos hq hH hne h0
  refine (row_power_from_near (gate odd s s) (bond odd) hH hne (bond_conserves hq.block)
    k t ha hfresh' (current_near hq hH h0 hne hs hd t)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)) hi.le)).trans_eq ?_
  dsimp only [rowError, p]
  ring

end Kpz.Graded
