import Kpz.Graded.Mean
import Kpz.ZeroMomentum.Average
import Kpz.Fibre.Chain

/-!
# The current in a frequency window

The loss from the Ward identity is of order v²N¹⁰ when the
register has N² particles. Balancing this with the 1/N remaining
after averaging gives the exponent 2/11.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set Kpz.Rows Kpz.Setting Kpz.Fibre
open scoped ENNReal

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] {odd : Fin d → Prop} [DecidablePred odd]
  {q : Matrix (Fin d) (Fin d) ℂ}

theorem spin_window (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ (A B : ℝ) (m : ℕ), 0 < A ∧ 0 < B ∧ ∀ N : ℕ, m ≤ N → ∀ k v : ℝ,
      Dk k ≠ 0 → 0 < v → ((bond odd).Ik q k (Icc (-v) v)).toReal ≤
        A / N + B * v^2 * (N : ℝ)^10 := by
  obtain ⟨_, C, _, _, hC, _, hc⟩ := growing_channels hq hH h0 hne
  have hM := meanConst_pos (d := d) (iota_pos hq hH hne h0)
  refine ⟨2 * meanConst d ((bond odd).iota q), 2 * C ^ 2, 4 + 2 * d + ⌈freshFactor d⌉₊,
    by positivity, by positivity, fun N hN k v hk hv => ?_⟩
  have hN' : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have h4 : 4 ≤ N^2 := by omega
  have hd : 2 * d ≤ N^2 := by omega
  have hf : freshFactor d ≤ (N^2 : ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈freshFactor d⌉₊ ≤ N^2 by omega))
  have := hq.register hne (N^2)
  obtain ⟨κ, _, ν, W, c, X, h⟩ := hc (N^2) hd
  have hw := X.average_window (bond_conserves hq.block) hH hne h0 hk hv.le (N := N) (by omega)
  refine hw.trans (add_le_add ?_ ?_)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mean_current hq hH h0 hne N h4 hd hf k) zero_le_two
  · have hb := (h k).1
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (mul_le_mul_of_nonneg_left hb (show 0 ≤ v * N by positivity)) 2) zero_le_two).trans_eq ?_
    push_cast
    ring

lemma optimize_window {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (m : ℕ) {v : ℝ} (hv : 0 < v)
    (hv' : v ≤ 1) : ∃ N : ℕ, m ≤ N ∧
    A / N + B * (2*v)^2 * (N : ℝ)^10 ≤ (A + 4 * B * (m + 2 : ℝ)^10) * v ^ ((2 : ℝ)/11) := by
  let w := v ^ ((2 : ℝ)/11)
  have hw : 0 < w := Real.rpow_pos_of_pos hv _
  have hw' : w ≤ 1 := Real.rpow_le_one hv.le hv' (by norm_num)
  have hw11 : w^11 = v^2 := by
    unfold w
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num
  let N := m + ⌈w⁻¹⌉₊
  have hN₁ : w⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by unfold N; push_cast; linarith)
  have hN : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN₁
  have hN₂ : w * N ≤ (m + 2 : ℝ) := by
    have e := Nat.ceil_lt_add_one (inv_nonneg.mpr hw.le)
    have e' := mul_le_mul_of_nonneg_left e.le hw.le
    rw [mul_add, mul_inv_cancel₀ hw.ne', mul_one] at e'
    unfold N; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨N, Nat.le_add_right _ _, ?_⟩
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ hN hw).mpr hN₁) ha.le
  · calc _ = 4 * B * (w*N)^10 * w := by rw [mul_pow, mul_pow, ← hw11]; ring
         _ ≤ _ := by gcongr

/-- The estimate holds at every momentum, including zero. -/
theorem even_current_upper (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ C > 0, ∀ v k : ℝ, 0 < v → ((bond odd).Ik q k (Icc (-v) v)).toReal ≤ C * v ^ ((2 : ℝ)/11) := by
  obtain ⟨A, B, m, ha, hb, h⟩ := spin_window hq hH h0 hne
  have hc := bond_conserves hq.block
  have hi := iota_pos hq hH hne h0
  let C := A + 4 * B * (m + 2 : ℝ)^10
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max C ((bond odd).iota q), by positivity, fun v k hv => ?_⟩
  have hm : (bond odd).Ik q k (Icc (-v) v) ≤
      ENNReal.ofReal (max C ((bond odd).iota q) * v ^ ((2 : ℝ)/11)) := by
    by_cases h1 : v ≤ 1
    · obtain ⟨N, hn, hN⟩ := optimize_window ha hb m hv h1
      have hs : Icc (-v) v ⊆ Ioo (-(2*v)) (2*v) :=
        Icc_subset_Ioo (by linarith) (by linarith)
      refine (measure_mono hs).trans ((bond odd).Ik_extend hc hH hne _ _ isOpen_Ioo ?_ k)
      filter_upwards [ae_Dk_ne_zero] with p hp
      refine (measure_mono Ioo_subset_Icc_self).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top ((bond odd).Ik q p) (Icc (-(2*v)) (2*v)))]
      exact ENNReal.ofReal_le_ofReal ((h N hn p (2*v) hp (by positivity)).trans
        (hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    · refine (measure_mono (subset_univ _)).trans ?_
      rw [(bond odd).Ik_univ hc hH hne]
      exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num))))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Kpz.Graded
