import Kpz.ThermalPressure.Expand
import Kpz.ThermalState.FusionSource

/-!
# Reality of end asymptotic coefficients from the physical axis
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion

variable {k : ℕ} {Z : ℝ → Family k} {J : ℝ → ℂ} {t : ℝ}

lemma variance_pos (i : RowIndex k) : 0 < variance i := by
  have hh := width_pos i
  have ha := zero_lt_one.trans_le (amplitude_one i.1)
  have hd : 0 < k := (Nat.zero_le _).trans_lt (height_lt i.1)
  unfold variance
  positivity

lemma real_axis (i : RowIndex k) {J : ℂ} {K L : ℝ} {F : ℝ → ℂ} (hk : 0 ≤ K)
    (hr : ∀ u, (F u).im = 0)
    (h : ∀ u : ℝ, L ≤ scale i u →
      ‖F u - J * leading i u‖ ≤ K * width i^2 / scale i u^5) : J.im = 0 := by
  by_contra he
  have hj := abs_pos.mpr he
  have hv := variance_pos i
  have hw := width_pos i
  let s := width i + height i.1
  have hp : 0 < s := by unfold s;positivity
  have ha := mul_pos hj hv
  obtain ⟨u,hu⟩ := exists_gt (max L (K * width i^2 * (1+s^2/4)^2 / (|J.im| * variance i)))
  let v := scale i u
  have ht : u ≤ v := (le_abs_self u).trans (le_add_of_nonneg_left hw.le)
  obtain ⟨hl,hb⟩ := max_lt_iff.mp (hu.trans_le ht)
  have hm : |u| ≤ v := le_add_of_nonneg_left hw.le
  have hc := scale_one i u
  change 1 ≤ v at hc
  have hz := zero_lt_one.trans_le hc
  have hq : denominator s u ≤ (1+s^2/4)*v^2 := by
    unfold denominator
    have hx : u^2 ≤ v^2 := by rw [←sq_abs];gcongr
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ v^2-1 by nlinarith)]
  have hq' : 0 < denominator s u := by unfold denominator;positivity
  have hy := (Complex.abs_im_le_norm _).trans (h u hl.le)
  rw [leading_real,Complex.sub_im,hr,zero_sub,abs_neg,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_add,abs_mul,abs_of_pos (div_pos hv (sq_pos_of_pos hq'))] at hy
  change |J.im| * (variance i / (denominator s u)^2) ≤ K * width i^2 / v^5 at hy
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at hy
  rw [div_lt_iff₀ ha] at hb
  apply (not_lt.mpr hy)
  calc
    K * width i^2 * (denominator s u)^2 ≤ K * width i^2 * ((1+s^2/4)*v^2)^2 := by gcongr
    _ = K * width i^2 * (1+s^2/4)^2 * v^4 := by ring
    _ < v * (|J.im| * variance i) * v^4 := by gcongr
    _ = _ := by ring

lemma ExpansionAlong.real (h : ExpansionAlong Z J t) (hz : Fusion.Regular Z)
    (i : RowIndex k) :
    (J t).im = 0 ∧ (deriv J t).im = 0 ∧ (deriv (deriv J) t).im = 0 := by
  obtain ⟨K,L,hk,h₀⟩ := h.value
  obtain ⟨K',L',hk',h₁⟩ := h.first
  obtain ⟨K'',L'',hk'',h₂⟩ := h.second
  have hx (s u : ℝ) : (Fusion.first Z s i u).im = 0 := by rw [hz.first_real];rfl
  refine ⟨real_axis (F:=fun u => Z t i u - 1) i hk
      (fun u => by simp [(hz.positive t i u).2]) (fun u => h₀ i u (inside_real u)),
    real_axis (F:=fun u => Fusion.first Z t i u) i hk' (hx t)
      (fun u => h₁ i u (inside_real u)),?_⟩
  exact real_axis (F:=fun u => Fusion.second Z t i u) i hk''
    (fun u => zero_imag_deriv (hz.first.derivative t i (inside_real u)) (fun s => hx s u))
    (fun u => h₂ i u (inside_real u))

lemma ExpansionAlong.hessian (h : ExpansionAlong Z J t) (hz : Fusion.Regular Z)
    (i : RowIndex k) : Expansion (Fusion.second Z t) (deriv (deriv J) t).re := by
  have hh : ((deriv (deriv J) t).re : ℂ) = deriv (deriv J) t :=
    Complex.ext rfl (h.real hz i).2.2.symm
  unfold Expansion
  rw [hh]
  exact h.second

end Kpz.ThermalPressure
