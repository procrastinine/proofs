import Kpz.ThermalPressure.Width

/-!
# Small exponential, logarithmic and quotient terms in the fusion equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {p q : ℕ}

def expm (F : Family d) : Family d := fun i z => Complex.exp (F i z) - 1
def logp (F : Family d) : Family d := fun i z => Complex.log (1 + F i z)

lemma Growth.mono (h : Growth p q F) (he : Remote fun i z => ‖G i z‖ ≤ ‖F i z‖) :
    Growth p q G := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(h.and he).mono fun _ _ ht => ht.2.trans ht.1⟩

lemma Growth.dominate (h : Growth p q F) (C : ℝ) (hc : 0 ≤ C)
    (he : Remote fun i z => ‖G i z‖ ≤ C * ‖F i z‖) :
    Growth p q G :=
  (h.smul (C:ℂ)).mono (he.mono fun i z ht => by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] using ht)

lemma Growth.bounded (h : Growth p q F) (C : ℝ) (hc : 0 ≤ C)
    (he : Remote fun i z => ‖G i z‖ ≤ C) :
    Growth p q (G*F) :=
  h.dominate C hc (he.mono fun i z ht => by
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))

lemma Growth.expm (h : Growth p q F) (hp : p < q) : Growth p q (expm F) :=
  h.dominate 2 (by norm_num)
    ((h.small hp one_pos).mono fun _ _ he => Complex.norm_exp_sub_one_le he)

lemma Growth.exp_tail (h : Growth p q F) (hp : p < q) :
    Growth (p*2) (q*2) (ThermalPressure.expm F - F) :=
  (h.power 2).mono ((h.small hp one_pos).mono fun i z he => by
    rw [Pi.pow_apply,Pi.pow_apply,norm_pow]
    exact Complex.norm_exp_sub_one_sub_id_le he)

lemma log_tail_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖Complex.log (1+z) - z‖ ≤ ‖z‖^2 := by
  refine (Complex.norm_log_one_add_sub_self_le (hz.trans_lt (by norm_num))).trans ?_
  have hh : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖z‖)]
    linarith
  rw [div_le_iff₀ (by norm_num)]
  gcongr

lemma Growth.log_tail (h : Growth p q F) (hp : p < q) :
    Growth (p*2) (q*2) (logp F - F) :=
  (h.power 2).mono ((h.small hp (by norm_num : (0:ℝ) < 1/2)).mono fun i z he => by
    rw [Pi.pow_apply,Pi.pow_apply,norm_pow]
    exact log_tail_bound he)

lemma Hol.expm (h : Hol F) : Hol (expm F) :=
  h.exp.sub (Hol.const fun _ => 1)

lemma Hol.logp (h : Hol F) (hg : Growth p q F) (hp : p < q) :
    Hol (logp F) := by
  refine (Remote.and h (hg.small hp (by norm_num : (0:ℝ) < 1/2))).mono ?_
  intro i z he
  have ht := Complex.mem_slitPlane_of_norm_lt_one (he.2.trans_lt (by norm_num))
  exact (analyticAt_clog ht).comp (f:=fun u => 1+F i u) ((analyticAt_const (v:=(1:ℂ))).fun_add he.1)

lemma Growth.reciprocal (h : Growth p q F) (hp : p < q) :
    Remote fun i z => 1+F i z ≠ 0 ∧ ‖(1+F i z)⁻¹‖ ≤ 2 := by
  refine (h.small hp (by norm_num : (0:ℝ) < 1/2)).mono ?_
  intro i z hz
  have hh := norm_sub_norm_le (1:ℂ) (-F i z)
  rw [norm_one,norm_neg,sub_neg_eq_add] at hh
  have hn : 0 < ‖1+F i z‖ := by linarith
  exact ⟨norm_pos_iff.mp hn,by rw [norm_inv,inv_le_iff_one_le_mul₀ hn];linarith⟩

end Kpz.ThermalPressure
