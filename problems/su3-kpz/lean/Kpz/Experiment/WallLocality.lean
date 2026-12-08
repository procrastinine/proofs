import Kpz.Experiment.CurrentLimit
import Kpz.Setting.OpenChain
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Locality of the time-integrated current, uniformly in the volume (proof of thm:wall)

For every Hermitian nearest-neighbour bond `η` the time-integrated current
`N_t = ∫_0^t τ_u(j_0) du` (`Kpz.Setting.Bond.Nt`) and the currents
`A_Λ(t) = ∫_0^t τ^Λ_u(j_0) du` of the frames `Λ = [b, b+L)` (`Bond.frameTransfer`) have word
coefficients that decay faster than every exponential of the word diameter, with one bound for
all frames (`frame_current_locality`, from the Lieb--Robinson bounds `Bond.tail_U`,
`Bond.tailΛ`).

The permutation chain is the swap bond: `finiteBondTransfer q b L t` is `A_Λ(t)` for
`swapBond d`, written with the current of eq:current in `finiteBondTransfer_eq`, and `Nt_swap`
identifies `N_t` with `Kpz.Transport.Nt`.
-/

noncomputable section
open Filter Set Finset Matrix Real MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- `A_Λ(t) = ∫_0^t τ^Λ_u(j_0) du` for the permutation chain and the frame `Λ = [b, b+L)`. -/
abbrev finiteBondTransfer (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) (t : ℝ) : Hs d :=
  (swapBond d).frameTransfer q b L t

lemma finiteBondTransfer_eq (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (L : ℕ) (t : ℝ) :
    finiteBondTransfer q b L t = ∫ u in (0:ℝ)..t, UΛ b L u (jv q 0) := by
  simp only [finiteBondTransfer, Bond.frameTransfer, jv_swap]

/-- `N_t` of the swap bond is the time-integrated current `Kpz.Transport.Nt` of the permutation chain. -/
lemma Nt_swap (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : (swapBond d).Nt q t = Nt q t := by
  simp only [Bond.Nt, Nt, jv_swap]

/-- **A single bound for every word coefficient of the time-integrated current, uniform in the
volume**: for every `B ≥ 1` there is `C` with `B^{bd w} |N_t(w)| ≤ C` and
`B^{bd w} |A_Λ(w)| ≤ C` for every word `w` and every frame `Λ`. The factorial dynamical tail
allows any geometric rate at fixed time. -/
theorem frame_current_locality (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t B : ℝ)
    (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Word d,
      B ^ (Setting.bd w) * ‖η.Nt q t w‖ ≤ C ∧
      ∀ b : ℤ, ∀ L : ℕ, B ^ (Setting.bd w) * ‖η.frameTransfer q b L t w‖ ≤ C := by
  have hM := η.M_pos
  set a := 8 * η.M * |t| with ha_def
  set K := B * ‖η.jv q 0‖ * exp (B * a) * exp a with hK_def
  have ha : 0 ≤ a := by rw [ha_def]; positivity
  have hB0 := zero_lt_one.trans_le hB
  have hK : 0 ≤ K := by rw [hK_def]; positivity
  have hK' : ‖η.jv q 0‖ ≤ K := by
    have h₁ := Real.one_le_exp (mul_nonneg hB0.le ha)
    have h₂ := Real.one_le_exp ha
    calc ‖η.jv q 0‖ = 1 * ‖η.jv q 0‖ * 1 * 1 := by ring
      _ ≤ K := by rw [hK_def]; gcongr
  have bound (w : Word d) (v : Hs d) (hv : ‖v‖ = ‖η.jv q 0‖)
      (htail : ∀ n : ℕ, ∀ y : ℤ, (n = 0 ∨ y ≤ -(n : ℤ) ∨ 1 + (n : ℤ) ≤ y) →
        ‖v - EL (Ns y) v‖ ≤ ‖η.jv q 0‖ * a ^ n / n.factorial * exp a) :
      B ^ (Setting.bd w) * ‖v w‖ ≤ K := by
    by_cases hw : w.support.Nonempty
    · obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_eq_sup _ hw Int.natAbs
      change Setting.bd w = y.natAbs at hy'
      set n := Setting.bd w - 1 with hn_def
      have hn : Setting.bd w ≤ n + 1 := by omega
      have hpos : n = 0 ∨ y ≤ -(n : ℤ) ∨ 1 + (n : ℤ) ≤ y := by omega
      have hs : ¬ SuppIn (Ns y) w := fun h => h hy rfl
      have hlo := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (v - EL (Ns y) v) w
      rw [lp.coeFn_sub, Pi.sub_apply, EL, cproj_apply_neg _ hs, sub_zero] at hlo
      have hvw := hlo.trans (htail n y hpos)
      calc B ^ Setting.bd w * ‖v w‖ ≤ B ^ (n + 1) * (‖η.jv q 0‖ * a ^ n / n.factorial * exp a) :=
            mul_le_mul (pow_le_pow_right₀ hB hn) hvw (norm_nonneg _) (by positivity)
        _ = B * ‖η.jv q 0‖ * ((B * a) ^ n / n.factorial) * exp a := by
            rw [pow_succ, mul_pow]; ring
        _ ≤ K := by
            rw [hK_def]; gcongr
            exact pow_div_factorial_le_exp _ (mul_nonneg hB0.le ha) n
    · have hy : w.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hw
      simp only [Setting.bd, hy, Finset.sup_empty, Nat.bot_eq_zero, pow_zero, one_mul]
      exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v w).trans (hv ▸ hK')
  have integralBound (V : ℝ → Hs d) (hc : Continuous V) (w : Word d)
      (hn : ∀ u : ℝ, ‖V u‖ = ‖η.jv q 0‖) (hT : ∀ u : ℝ, ∀ n : ℕ, ∀ y : ℤ,
        (n = 0 ∨ y ≤ -(n : ℤ) ∨ 1 + (n : ℤ) ≤ y) →
        ‖V u - EL (Ns y) (V u)‖
          ≤ ‖η.jv q 0‖ * (8 * η.M * |u|) ^ n / n.factorial * exp (8 * η.M * |u|)) :
      B ^ (Setting.bd w) * ‖(∫ u in (0 : ℝ)..t, V u) w‖ ≤ |t| * K := by
    let G := innerSL ℂ (ew w)
    have hg (v : Hs d) : G v = v w := by simp [G, inner_ew_left]
    rw [← hg, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun u => G (V u)) (C := K / B ^ (Setting.bd w)) (fun u hu => by
        have hu' : |u| ≤ |t| := by
          rcases le_total 0 t with ht | ht <;>
            simp [Set.uIoc, ht] at hu <;> rcases hu with ⟨h₁, h₂⟩ <;>
            rw [abs_le] <;> constructor <;> grind [le_abs_self, neg_abs_le]
        rw [hg, le_div_iff₀ (pow_pos hB0 _), mul_comm]
        apply bound w _ (hn u)
        intro n y hy
        apply (hT u n y hy).trans
        rw [ha_def]; gcongr)
    simp only [sub_zero] at hh
    apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hB0.le _)).trans_eq
    field_simp
  refine ⟨|t| * K, by positivity, fun w => ⟨?_, ?_⟩⟩
  · apply integralBound (fun u => η.U u (η.jv q 0)) (η.continuous_U _) w (fun u => η.norm_U _ _)
    intro u n y hy
    exact η.tail_U (a := 0) (r := 2) (η.jv_mem 0) n y (by push_cast; omega) u
  · intro b L
    apply integralBound (fun u => η.UΛ b L u (η.jv q 0))
      ((η.analytic_KΛloc b L).continuous_U _) w (fun u => η.norm_UΛ _ _ _ _)
    intro u n y hy
    exact η.tailΛ b L (a := 0) (r := 2) (η.jv_mem 0) n y (by push_cast; omega) u

end Kpz.Experiment
