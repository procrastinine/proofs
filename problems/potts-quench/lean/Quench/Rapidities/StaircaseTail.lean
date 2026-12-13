module

public import Quench.Rapidities.Crossing
public import Quench.Rapidities.TranslatedMass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability of the discrepancy without a termwise expansion of the phases
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem tail_integrable : Integrable (fun x => tail |x|) := by
  refine even_integrable (fun x => by rw [abs_neg]) ?_
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pi_pos) 0).div_const π
  have hm : Measurable (fun x => tail |x|) :=
    (continuous_const.sub (cumulative_continuous.comp continuous_abs)).measurable
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := (mem_Ioi.mp hx).le
  rw [norm_of_nonneg (tail_pos _).le,abs_of_nonneg hx',← density_tail_eq,density_tail]
  exact div_le_div_of_nonneg_right (arctan_le_self (exp_pos _).le) pi_pos.le

theorem cumulative_bound (x : ℝ) : |cumulative x| ≤ 1/4 := by
  have h₁ := tail_pos x
  have h₂ := tail_pos (-x)
  rw [tail,cumulative_neg] at h₂
  unfold tail at h₁
  rw [abs_le]
  constructor <;> linarith

theorem free_integrable (u : Fin n → ℝ) :
    Integrable (fun x => 2*(n:ℝ)*cumulative x - count u x) := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp (count_bot u)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (count_top u)
  let I := Set.Icc (min a 0) (max b 0)
  have hi : Integrable (I.indicator (fun _ => (n:ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have hj := tail_integrable.const_mul (2*(n:ℝ))
  refine (hj.add hi).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Pi.add_apply,norm_eq_abs]
  by_cases hx : x ∈ I
  · rw [Set.indicator_of_mem hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(n:ℝ) by positivity)]
    nlinarith [count_bound u x,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (tail_pos |x|).le,
      mul_le_mul_of_nonneg_left (cumulative_bound x) (Nat.cast_nonneg (α := ℝ) n)]
  rw [Set.indicator_of_notMem hx,add_zero]
  have ht : 0 ≤ 2*(n:ℝ)*tail |x| := mul_nonneg (by positivity) (tail_pos _).le
  rcases le_total 0 x with hl|hl
  · have hu : b ≤ x := by
      by_contra! hh
      exact hx ⟨(min_le_right _ _).trans hl,hh.le.trans (le_max_left _ _)⟩
    rw [abs_of_nonneg hl] at ht ⊢
    rw [hb _ hu,show 2*(n:ℝ)*cumulative x - n/2 = -(2*(n:ℝ)*tail x) by unfold tail;ring,
      abs_neg,abs_of_nonneg ht]
  have hu : x ≤ a := by
    by_contra! hh
    exact hx ⟨(min_le_left _ _).trans hh.le,hl.trans (le_max_right _ _)⟩
  rw [abs_of_nonpos hl] at ht ⊢
  rw [ha _ hu,show 2*(n:ℝ)*cumulative x - (-(n:ℝ)/2) = 2*(n:ℝ)*tail (-x) by
    rw [tail,cumulative_neg];ring,abs_of_nonneg ht]

/-- Zero constant at infinity and a strict contraction in translated
interval mass suffice, including for a rational scattering phase. -/
theorem CriticalKernel.discrepancy_integrable (g : CriticalKernel ξ K R m)
    (hp : PositiveSmoothing R) (u : Fin n → ℝ) (hz : Tendsto z atTop (𝓝 ((n:ℝ)/2)))
    (hb : ∀ x, ‖discrepancy u z x‖ ≤ 1)
    (hd : ∀ t, HasDerivAt z (2*(n:ℝ)*density t + remainder R (discrepancy u z) t) t) :
    Integrable (discrepancy u z) := by
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : Measurable (discrepancy u z) := hc.measurable.sub (count_measurable u)
  have ht : Tendsto (discrepancy u z) atTop (𝓝 0) := by
    rw [← sub_self ((n:ℝ)/2)]
    exact hz.sub (tendsto_const_nhds.congr' ((count_top u).mono fun _ h => h.symm))
  have hr : (∫ s, ‖R s‖) < 1 := by
    simp_rw [norm_of_nonneg (hp.nonneg _),g.mass]
    linarith [g.half hp]
  refine integrable_of_dressing g.resolvent hr hm hb (free_integrable u) fun x => ?_
  have he := dressed_from_tail g.resolvent g.smooth g.derivative hm hb ht
    (L := 2*(n:ℝ)) (by rw [show 2*(n:ℝ)/4 = n/2 by ring];exact hz) hd x
  rw [convolution_flip (discrepancy u z) R x] at he
  change z x - count u x = _
  linarith

end Quench.Bethe
end
