module

public import Squeezing.LayerShell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The ordered radius by a charge tilt

The charge moment generating function yields the scalar function
$P_u(s)=\log(2\cosh(us))-us^2$ for $u=\alpha J$. On the ordered side
its unique maximum on $[0,1/2]$ is the positive solution of
$\tanh(us)=2s$. This characterization will give exponential bounds
without any asymptotic expansion of binomial coefficients.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

def pressure (u s : ℝ) := Real.log (2*Real.cosh (u*s)) - u*s^2

structure Ordered (u m : ℝ) : Prop where
  positive : 0 < u
  radius : 0 < m
  stationary : Real.tanh (u*m) = 2*m

def slope (x : ℝ) := Real.tanh x / x

variable {x u v m r : ℝ}

theorem tanh_derivative (x : ℝ) : HasDerivAt Real.tanh (1/Real.cosh x^2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos _).ne'
  rw [←pow_two,←pow_two,Real.cosh_sq_sub_sinh_sq] at h
  rw [show (Real.sinh / Real.cosh) = Real.tanh from funext fun t =>
    (Real.tanh_eq_sinh_div_cosh t).symm] at h
  exact h

theorem tanh_continuous : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (tanh_derivative x).continuousAt

theorem tanh_increasing : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_derivative x).deriv]
  have := Real.cosh_pos x
  positivity

theorem slope_derivative (hx : 0 < x) :
    HasDerivAt slope ((x-Real.sinh x*Real.cosh x)/(x*Real.cosh x)^2) x := by
  have ht : slope = fun t => Real.sinh t/(t*Real.cosh t) := by
    funext t
    rw [slope,Real.tanh_eq_sinh_div_cosh]
    ring
  rw [ht]
  convert! (Real.hasDerivAt_sinh x).div ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x))
    (mul_pos hx (Real.cosh_pos _)).ne' using 1
  simp only [Pi.mul_apply]
  congr 1
  linear_combination -x*Real.cosh_sq_sub_sinh_sq x

theorem slope_decreasing : StrictAntiOn slope (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun x hx => (slope_derivative (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  intro x hx
  have h : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
  rw [(slope_derivative h).deriv]
  have hh := Real.self_lt_sinh_iff.mpr h
  have hc := Real.cosh_pos x
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (hh.trans_le (le_mul_of_one_le_right (h.trans hh).le (Real.one_le_cosh x))))
    (by positivity)

theorem pressure_derivative (u s : ℝ) :
    HasDerivAt (pressure u) (u*(Real.tanh (u*s)-2*s)) s := by
  have hi := hasDerivAt_id' s
  have hc := Real.cosh_pos (u*s)
  convert! ((((Real.hasDerivAt_cosh (u*s)).comp s (hi.const_mul u)).const_mul 2).log
    (show (2:ℝ)*Real.cosh (u*s) ≠ 0 by positivity)).sub ((hi.pow 2).const_mul u) using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  norm_num
  field_simp

namespace Ordered

variable (h : Ordered u m)

include h

theorem bound : m < 1/2 := by linarith [Real.tanh_lt_one (u*m),h.stationary]

theorem slope_eq : slope (u*m) = 2/u := by
  have hu := h.positive
  have hm := h.radius
  rw [slope,h.stationary]
  field_simp

theorem increasing {s : ℝ} (hs : 0 < s) (he : s < m) :
    2*s < Real.tanh (u*s) := by
  have hu := h.positive
  have ht := slope_decreasing (Set.mem_Ioi.mpr (mul_pos hu hs))
    (Set.mem_Ioi.mpr (mul_pos hu h.radius)) (mul_lt_mul_of_pos_left he hu)
  rw [h.slope_eq,slope] at ht
  field_simp at ht
  linarith

theorem decreasing {s : ℝ} (hs : m < s) : Real.tanh (u*s) < 2*s := by
  have hu := h.positive
  have he := h.radius.trans hs
  have ht := slope_decreasing (Set.mem_Ioi.mpr (mul_pos hu h.radius))
    (Set.mem_Ioi.mpr (mul_pos hu he)) (mul_lt_mul_of_pos_left hs hu)
  rw [h.slope_eq,slope] at ht
  field_simp at ht
  linarith

theorem strict {s : ℝ} (hs : 0 ≤ s) (ht : s ≠ m) :
    pressure u s < pressure u m := by
  have hc : Continuous (pressure u) :=
    continuous_iff_continuousAt.mpr fun x => (pressure_derivative u x).continuousAt
  rcases lt_or_gt_of_ne ht with ha|ha
  · have hmono : StrictMonoOn (pressure u) (Set.Icc 0 m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(pressure_derivative u x).deriv]
      exact mul_pos h.positive (sub_pos.mpr (h.increasing hx.1 hx.2))
    exact hmono ⟨hs,ha.le⟩ ⟨h.radius.le,le_rfl⟩ ha
  · have hanti : StrictAntiOn (pressure u) (Set.Ici m) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(pressure_derivative u x).deriv]
      exact mul_neg_of_pos_of_neg h.positive (sub_neg.mpr (h.decreasing hx))
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha.le) ha

theorem gap {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ s ∈ Set.Icc (0:ℝ) (1/2),
    ε ≤ |s-m| → pressure u s + δ ≤ pressure u m := by
  let A := Set.Icc (0:ℝ) (1/2) ∩ {s | ε ≤ |s-m|}
  have hc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  by_cases ha : A.Nonempty
  · have hp : Continuous (pressure u) :=
      continuous_iff_continuousAt.mpr fun x => (pressure_derivative u x).continuousAt
    obtain ⟨s,hs,hm⟩ := hc.exists_isMaxOn ha hp.continuousOn
    have ht : s ≠ m := by
      intro ht
      have hh : ε ≤ |s-m| := hs.2
      rw [ht,sub_self,abs_zero] at hh
      exact he.not_ge hh
    refine ⟨_,sub_pos.mpr (h.strict hs.1.1 ht),fun x hx hδ => ?_⟩
    linarith only [show pressure u x ≤ pressure u s from hm ⟨hx,hδ⟩]
  · exact ⟨1,one_pos,fun s hs hh => False.elim (ha ⟨s,hs,hh⟩)⟩

theorem comparison (g : Ordered v r) (huv : u < v) : m < r := by
  have ht := tanh_increasing (mul_lt_mul_of_pos_right huv h.radius)
  rw [h.stationary] at ht
  rcases lt_trichotomy m r with hh|hh|hh
  · exact hh
  · rw [hh,g.stationary] at ht
    exact False.elim (lt_irrefl _ ht)
  · exact False.elim ((g.decreasing hh).not_ge ht.le)

end Ordered

theorem slope_at_zero : Tendsto slope (𝓝[>] 0) (𝓝 1) := by
  have ht := (tanh_derivative 0).tendsto_slope_zero_right
  simp only [zero_add,Real.tanh_zero,sub_zero,smul_eq_mul,Real.cosh_zero,one_pow,div_one] at ht
  exact ht.congr' (Eventually.of_forall fun x => by unfold slope; ring)

theorem ordered_exists (hu : 2 < u) : ∃ m, Ordered u m := by
  have h : 0 < u := by linarith
  have he := slope_at_zero.eventually (eventually_gt_nhds
    (show 2/u < 1 by rw [div_lt_iff₀ h]; linarith))
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x < u/2 :=
    (eventually_lt_nhds (half_pos h)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hh,hx'⟩ := (hgt.and (he.and hl)).exists
  let f t := Real.tanh (u*t) - 2*t
  have hcont : Continuous f := (tanh_continuous.comp
    (continuous_const.mul continuous_id')).sub (continuous_const.mul continuous_id')
  have ha : 0 < f (x/u) := by
    unfold f
    rw [mul_div_cancel₀ _ h.ne']
    rw [slope,div_lt_div_iff₀ h hx] at hh
    field_simp
    linarith
  have hb : f (1/2) < 0 := by unfold f; linarith [Real.tanh_lt_one (u*(1/2))]
  have ht : x/u ≤ 1/2 := by rw [div_le_iff₀ h]; linarith
  obtain ⟨m,hm,hm'⟩ := intermediate_value_Icc' ht hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (1/2)) (f (x/u)) from ⟨hb.le,ha.le⟩)
  exact ⟨m,h,(div_pos hx h).trans_le hm.1,sub_eq_zero.mp hm'⟩

end Squeezing.Layer.Thermal
