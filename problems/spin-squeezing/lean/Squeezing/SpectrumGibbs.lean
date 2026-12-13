module

public import Squeezing.SpectrumClipping

@[expose] public section

/-!
# A criterion from static moments of a Gibbs spectrum
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

/-- In spin units the hypotheses are concentration of the order radius,
an averaged self-commutator small compared with the charge spacing,
the axial susceptibility, and bounded squared transition energy in
the forward and reverse thermal weights. -/
structure Ordered {r : ℝ} (d : Scale) (g : ∀ n, Gibbs r (d.step n)) : Prop where
  radius : Tendsto (fun n => (g n).defect) atTop (𝓝 0)
  comm : Tendsto (fun n => (g n).asymmetry / d.step n) atTop (𝓝 0)
  variance : Tendsto (fun n => r * (g n).moment) atTop (𝓝 1)
  energy : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (g n).gaps ≤ C

namespace Ordered

variable {d : Scale} {r : ℝ} {g : ∀ n, Gibbs r (d.step n)}

theorem control (h : Ordered d g) : Control (fun n => (g n).law) := by
  have hp := (g 0).scale
  obtain ⟨C,hc,hC⟩ := h.energy
  constructor
  · refine ⟨r*C,by positivity,?_⟩
    filter_upwards [hC] with n hn
    exact (g n).total.trans (mul_le_mul_of_nonneg_left hn hp.le)
  · refine ⟨r*2,by positivity,?_⟩
    filter_upwards [h.radius.eventually_lt_const zero_lt_one] with n hn
    exact (g n).mass_bound.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
  · intro k hk ε he
    have hh : Tendsto (fun n => r * (g n).moment + r*k^2*(g n).defect) atTop (𝓝 1) := by
      simpa using h.variance.add (h.radius.const_mul (r*k^2))
    filter_upwards [hh.eventually_lt_const (lt_add_of_pos_right _ he)] with n hn
    exact ((g n).capped_bound hk.le).trans hn.le
  refine ⟨8/r+1,by positivity,?_⟩
  intro k hk
  have hk' : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hl : Tendsto (fun n => (g n).defect + k*((g n).asymmetry/d.step n) +
      k*r^2*d.step n*C) atTop (𝓝 0) := by
    simpa using (h.radius.add (h.comm.const_mul k)).add ((d.small.const_mul (k*r^2)).mul_const C)
  filter_upwards [d.small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    hC,h.variance.eventually_lt_const one_lt_two,
    hl.eventually_lt_const (one_div_pos.mpr hk')] with n hd hn hv ha
  have hm : (g n).moment ≤ 2/r := (le_div_iff₀' hp).mpr hv.le
  have hh : 4/k^2 * (g n).moment ≤ 8/r/k := calc
    _ ≤ 4/k * (2/r) := by
      apply mul_le_mul_of_nonneg_left hm (show 0 ≤ 4/k^2 by positivity) |>.trans
      gcongr
      nlinarith
    _ = _ := by ring
  apply le_trans _ ((g n).clipped_lower hk hd.le)
  have hδ := d.pos n
  linear_combination hh + ha.le + (k*r^2*d.step n)*hn

/-- A single line in the equilibrium transition spectrum is necessary
and sufficient for the minimum filtered response on at least one
growing, sub-square-root sequence of times. -/
theorem line_iff (h : Ordered d g) :
    (∃ u : ℕ → ℝ, Window d u ∧
       Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) ↔
    Line (fun n => (g n).law) := by
  rw [← h.control.line_iff d]
  exact exists_congr fun _ => and_congr_right fun hu => h.control.power_limit hu

theorem central_iff (h : Ordered d g) :
    (∃ u : ℕ → ℝ, Window d u ∧
       Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) ↔
    Central (fun n => (g n).law) 1 := by
  rw [h.line_iff]
  exact ⟨h.control.central,h.control.line⟩

theorem every_iff (h : Ordered d g) :
    (∀ u : ℕ → ℝ, Window d u →
       Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) ↔
    Low d (fun n => (g n).law) 1 := by
  rw [← every_window_iff h.control.total d]
  exact forall_congr' fun _ => forall_congr' fun hu => h.control.power_limit hu

end Ordered

end Squeezing.RotationSpectrum
