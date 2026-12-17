import Kpz.ThermalRegister.ThermalCost

/-!
# Polynomial prefactor and uniform absorption time

The tracial supersolution uses (s+1)² log(s+2). A fixed change of
constant puts the bound in terms of s² log(2s), including s=1. The
same constant is used for both sweep directions.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

/-- Enlargement of the tracial absorption coefficient to cover all
positive widths. -/
def timeFactor (a : ℝ) := (log 2)⁻¹ + 8 * |a|

theorem timeFactor_pos (a : ℝ) : 0 < timeFactor a := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold timeFactor
  positivity

theorem time_bounds (a : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ timeFactor a * s^2 * log (2*s) ∧
    a * (s+1)^2 * log (2+s) ≤ timeFactor a * s^2 * log (2*s) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hlog : log 2 ≤ log (2*s) := log_le_log (by norm_num) (by linarith)
  have h₁ : log (2+s) ≤ 2 * log (2*s) := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← log_pow]
    push_cast
    exact log_le_log (by positivity) (by nlinarith)
  have hlog' : 0 < log (2+s) := log_pos (by linarith)
  constructor
  · calc
      1 = (log 2)⁻¹ * 1 * log 2 := by rw [mul_one, inv_mul_cancel₀ h₂.ne']
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right (by positivity))
          (one_le_pow₀ hs) zero_le_one (timeFactor_pos a).le) hlog h₂.le
          (mul_nonneg (timeFactor_pos a).le (sq_nonneg s))
  · calc
      _ ≤ |a| * (2*s)^2 * (2 * log (2*s)) := by
        gcongr
        · exact le_abs_self _
        · linarith
      _ = 8 * |a| * s^2 * log (2*s) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) (h₂.trans_le hlog).le

theorem exponential_bound {s r c C K : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (hc : 0 < c) (hC : 0 < C) (hK : C / c ≤ K) :
    exp (-c*r/(C*s^2*log (2*s))) ≤ exp (-(r/(K*s^2*log (2*s)))) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hl : 0 < log (2*s) := log_pos (by linarith)
  rw [exp_le_exp, neg_mul, neg_div, neg_le_neg_iff,
    show c*r/(C*s^2*log (2*s)) = r/(C/c*s^2*log (2*s)) by field_simp]
  exact div_le_div_of_nonneg_left hr (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg s)) hl.le)

theorem polynomial_bound {p : ℕ} {s r B D H K : ℝ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hb : B ≤ (s+1)^p) (hd : D ≤ (s+1)^p) (hk : H ≤ K) :
    H * B^2 * D^4 * r ≤ K * (s+r)^(6*p+1) := by
  have hs' := zero_le_one.trans hs
  have hr' := zero_le_one.trans hr
  have h : (s+1)^p ≤ (s+r)^p := by gcongr
  calc
    _ ≤ K * ((s+r)^p)^2 * ((s+r)^p)^4 * (s+r) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hk (pow_le_pow_left₀ hB (hb.trans h) 2)
        (by positivity) (hH.trans hk)) (pow_le_pow_left₀ hD (hd.trans h) 4)
        (by positivity) (mul_nonneg (hH.trans hk) (sq_nonneg _)))
        (le_add_of_nonneg_left hs') hr'
        (mul_nonneg (mul_nonneg (hH.trans hk) (sq_nonneg _)) (by positivity))
    _ = _ := by rw [mul_comm 6 p, pow_succ (s+r) (p*6), pow_mul]; ring

variable [NeZero d] [Nonempty α] {η : Bond d} {β c H K B : ℝ} {R : Gate α d}
  {p s : ℕ}

theorem Scales.buffer (C : Scales (A := A) Sec R B) (he : η.h = toCfg S.h)
    (hr : Rotates R A S.V) (hc : 0 < c) (hH : 0 ≤ H) (h : ThermalRate η β c H)
    (hs : 1 ≤ s) (hb : B ≤ ((s:ℝ)+1)^p) (hd : Fintype.card α ≤ (s+1)^p)
    {T : ℝ} (hT : 0 < T)
    (L : Blocks C.grading (stepKernel (A := A) η β R Sec) (T*(s:ℝ)^2*log (2*s)))
    (hk : cost η β H ≤ K) (hk' : T / c ≤ K) :
    BufferDecay K (6*p+1) s (weightedStep η β R) ∧
    BufferDecay K (6*p+1) s (reverseWeight η β R) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hd' : (Fintype.card α:ℝ) ≤ ((s:ℝ)+1)^p := by exact_mod_cast hd
  have h₀ := cost_nonneg η β hH
  have hle (k : ℕ) := mul_le_mul
    (polynomial_bound hs' (show 1 ≤ (k:ℝ)+1 by simp)
      (zero_le_one.trans C.size) (Nat.cast_nonneg _) h₀ hb hd' hk)
    (exponential_bound hs' (by positivity : (0:ℝ) ≤ k+1) hc hT hk')
    (exp_pos _).le (show 0 ≤ K * ((s:ℝ)+(k+1))^(6*p+1) from
      mul_nonneg (h₀.trans hk) (by positivity))
  exact ⟨fun k => (C.cost_bound he hr hH h L k).1.trans (hle k),
    fun k => (C.cost_bound he hr hH h L k).2.trans (hle k)⟩

end Kpz.ThermalRegister
