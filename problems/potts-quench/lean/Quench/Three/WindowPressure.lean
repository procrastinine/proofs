module

public import Quench.Three.Decay
public import Quench.Three.Spin.Ceiling
public import Quench.Potts.Marks.SquareModes

/-!
# Damping a marked pair on a long, thin torus
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

open SpinTorus

variable {n m h : ℕ} {p q d u θ K δ : ℝ}

local notation "c₃" => (2*π/15:ℝ)

theorem row_shorten (h : n ≤ m) :
    unmarked Colour (SpinTorus.scale normalization) (bond ell) n m ≤
      growth Colour normalization n ^ (m-n) *
        unmarked Colour (SpinTorus.scale normalization) (bond ell) n n := by
  obtain ⟨S⟩ := row_spectrum Colour n
  rw [← S.squareSize_mul calibrated,← S.squareSize_mul calibrated n,mul_left_comm,← pow_add,Nat.sub_add_cancel h]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (growth_pos calibrated n).le _)
  exact sum_le_sum fun i _ => pow_le_pow_of_le_one ((S.line i).square_nonneg _ _)
    ((S.line i).square_le_one _ ell_pos.le ell_upper) h

theorem growth_ge : ∀ᶠ n in atTop, 1 ≤ growth Colour normalization n := by
  filter_upwards [(growth_limit calibrated vacuum_limit).eventually
    (lt_mem_nhds (show (0:ℝ) < c₃ by positivity))] with n hn
  exact (one_le_exp_iff.mpr (pos_of_mul_pos_right hn (Nat.cast_nonneg n)).le).trans_eq
    (exp_log (growth_pos calibrated n))

theorem row_upper (hp : c₃ < p) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      ∀ S : RowSpectrum Colour n, S.squareSize ell m ≤ U * exp (p*n/m) := by
  obtain ⟨H⟩ := torus
  obtain ⟨U,hU,hu⟩ := square_bounded calibrated H
  obtain ⟨N,hN⟩ := eventually_atTop.1 growth_ge
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    (growth_limit calibrated vacuum_limit).eventually (gt_mem_nhds hp)] with m hm hM h
  intro n hn S
  have hw := hN n (hM.trans hn)
  have h₁ : 0 ≤ S.squareSize ell m := sum_nonneg fun i _ =>
    pow_nonneg ((S.line i).square_nonneg _ _) _
  refine (le_mul_of_one_le_right h₁ (show 1 ≤ growth Colour normalization n ^ m from one_le_pow₀ hw)).trans ?_
  rw [S.squareSize_mul calibrated,unmarked_swap calibrated (hm.trans_le hn) hm,mul_comm U]
  refine (row_shorten hn).trans (mul_le_mul ?_ (hu m hm)
    ((pow_pos (growth_pos calibrated m) _).le.trans (unmarked_lower calibrated m m))
    (exp_pos _).le)
  refine (pow_le_pow_right₀ (hN _ hM) (Nat.sub_le n m)).trans ?_
  rw [← log_le_iff_le_exp (pow_pos (growth_pos calibrated m) n),log_pow,
    le_div_iff₀ (by positivity)]
  exact (by linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) n)])

theorem heat_upper (hp : c₃ < p) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      heatSize Colour ell n m ≤ U * exp (p*n/m) := by
  obtain ⟨U,hU,hu⟩ := calibrated.torus_upper bounded_heat one_pos
  have hv := velocity_pos ell_pos.le ell_upper
  have h := pressure_scaled.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨U,one_pos.trans_le hU,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with m he hm
  intro n hn
  have hβ : 0 ≤ (m:ℝ)/velocity ell := by positivity
  have h₁ := hm.trans_le hn
  refine (calibrated.heatSize_le h₁ (Nat.cast_nonneg m)).trans ?_
  rw [← log_le_log_iff (ring_pos _ _ _ _) (by positivity : 0 < U * exp (p*n/m)),
    log_partition_split Colour hβ,log_mul (one_pos.trans_le hU).ne' (exp_pos _).ne',log_exp,
    add_comm (log U)]
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    change (m:ℝ)*excessPressure Colour (m/velocity ell) < p at he
    linarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) n)]
  have hw := hu m hm
  rw [torusValue,one_mul] at hw
  have h₂ := log_le_log (ring_pos _ _ _ _) hw
  rw [log_partition_split Colour hβ] at h₂
  have ha : 0 ≤ excessPressure Colour (m/velocity ell) :=
    sub_nonneg.mpr (action_le_bulk _ hβ)
  exact ((ringAction Colour hβ).defect_le hm hn).trans
    ((le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg m) ha)).trans h₂)


theorem heat_lower (hq : q < c₃) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      ∀ t : ℝ, t ≤ m+1 →
        exp (q*n/m) ≤ exp (2*penalty Colour) * heatSize Colour ell n t := by
  have hv := velocity_pos ell_pos.le ell_upper
  have hc : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
      (m:ℝ) ≤ m+1)) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => (m:ℝ) * excessPressure Colour ((m+1)/velocity ell))
      atTop (𝓝 c₃) := by
    have he := pressure_scaled.comp hc
    have h₁ := he.div_atTop hc
    have h₂ := he.sub h₁
    rw [sub_zero] at h₂
    refine h₂.congr' ?_
    filter_upwards with m
    simp only [Function.comp_apply,mul_div_cancel_left₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
    ring
  filter_upwards [hp.eventually (lt_mem_nhds hq),eventually_gt_atTop 0] with m he hm
  intro n hn t ht
  have hmn := hm.trans_le hn
  have hw : (m:ℝ)+1 ≤ 2*n := by exact_mod_cast (show m+1 ≤ 2*n by omega)
  have hβ : 0 ≤ ((m:ℝ)+1) / velocity ell := by positivity
  have h₁ := (pressure_sandwich Colour hβ hmn).2
  refine le_trans ?_ ((calibrated.partition_le hmn (by positivity) hw).trans
    (mul_le_mul_of_nonneg_left (heatSize_mono ell_pos.le ell_upper n ht) (exp_pos _).le))
  rw [← le_log_iff_exp_le (ring_pos _ _ _ _)]
  refine le_trans ?_ h₁
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) n)]
end Quench.Potts.Three
end
