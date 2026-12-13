module

public import Squeezing.SpectrumDecision

@[expose] public section

/-!
# Unfiltered response from the thermal velocity

An ordered spectrum already controls the low frequencies. If the
raising intensities are bounded, the charge variance cannot escape
to large charges along a line spectrum. This lets a mean square
velocity estimate control even the response at zero rescaled time.
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

namespace Law
variable (s : Law)

def mismatch := s.avg (fun i => (s.gap i - s.charge i)^2)

theorem mismatch_nonneg : 0 ≤ s.mismatch := s.avg_nonneg (fun _ => sq_nonneg _)

theorem error_le_mismatch : s.error ≤ s.mismatch :=
  s.avg_mono (fun _ => min_le_right ..)

theorem total_upper {t : ℝ} (ht : 0 < t) :
    s.total ≤ (1+t)*s.axial + (1+1/t)*s.mismatch := by
  rw [axial,mismatch,←avg_mul,←avg_mul,←avg_add]
  apply s.avg_mono
  intro i
  field_simp
  linear_combination sq_nonneg ((1+t)*s.charge i - s.gap i)

theorem power_le_total (u : ℝ) : s.power u ≤ s.total :=
  s.avg_mono fun _ => mul_le_of_le_one_right (sq_nonneg _) (sinc_cap _)

end Law

variable {d : Scale} {r ε : ℝ} {g : ∀ n, Gibbs r (d.step n)} {s : ℕ → Law}

theorem line_of_mismatch (hm : Tendsto (fun n => (s n).mismatch) atTop (𝓝 0)) :
    Line s :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => Law.error_nonneg _) (fun _ => Law.error_le_mismatch _)

theorem Control.capped_floor (h : Control s) (hl : Line s)
    {t : ℝ} (ht : 0 < t) :
    ∃ k, 0 < k ∧ ∀ᶠ n in atTop, 1-t ≤ (s n).capped k := by
  obtain ⟨C,hC,hc⟩ := h.mass
  obtain ⟨k,hk,hk'⟩ := h.deficit (show 0 < t/3 by positivity)
  refine ⟨k,hk,?_⟩
  let a := (t/3)/C
  have ha : 0 < a := by unfold a; positivity
  have hu := Tendsto.const_mul (k^2 + k^2/a) hl
  rw [mul_zero] at hu
  filter_upwards [hc,hk',hu.eventually_lt_const (show 0 < t/3 by positivity)] with n hn h₁ h₂
  have h₃ : a*(s n).mass ≤ t/3 := by
    apply (mul_le_mul_of_nonneg_left hn ha.le).trans_eq
    exact div_mul_cancel₀ _ hC.ne'
  linarith only [h₁,h₂,h₃,(s n).band_bound hk ha,(s n).error_nonneg]

theorem Gibbs.axial_capped (a : Gibbs r ε) {B k : ℝ}
    (hb : 1 ≤ B) (hr : ∀ i, a.row i ≤ B) (hk : 0 ≤ k) :
    a.law.axial + (B-1)*a.law.capped k ≤ B*(r*a.moment + r*k^2*a.defect) := by
  rw [Law.axial,Law.capped,a.charge_avg (fun q => q^2),
    a.charge_avg (fun q => clip k q^2),Gibbs.moment,Gibbs.defect,
    Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_clip hk (a.q i)) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (clip_le (a.q i) k hk) 2
  rw [sq_abs] at h1
  rw [sq_abs,sq_abs] at h2
  have h₃ := mul_le_mul (le_abs_self (a.row i-1)) h1 (sq_nonneg _) (abs_nonneg _)
  have hp := a.prob i
  have ht := a.scale
  have hh := sub_nonneg.mpr (hr i)
  have hB : 0 ≤ B := by linarith
  linear_combination (B*r*a.p i)*h₃ + (r*a.p i*(B-a.row i))*h2

theorem Ordered.axial_upper (h : Ordered d g) (hl : Line (fun n => (g n).law))
    {B : ℝ} (hb : 1 ≤ B) (hr : ∀ᶠ n in atTop, ∀ i, (g n).row i ≤ B) :
    Upper (fun n => (g n).law.axial) 1 := by
  intro t ht
  have hB : 0 < B := zero_lt_one.trans_le hb
  obtain ⟨k,hk,hk'⟩ := h.control.capped_floor hl (show 0 < t/(2*B) by positivity)
  have hv := (h.variance.add (h.radius.const_mul (r*k^2))).const_mul B
  rw [mul_zero,add_zero,mul_one] at hv
  filter_upwards [hr,hk',hv.eventually_lt_const (show B < B+t/2 by linarith)] with n hn hc hh
  have hu := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hb)
  have he : (B-1)*(t/(2*B)) ≤ t/2 := by
    field_simp
    linarith only [ht]
  linarith only [hu,hh,he,(g n).axial_capped hb hn hk.le]

theorem Ordered.total_upper (h : Ordered d g)
    (hm : Tendsto (fun n => (g n).law.mismatch) atTop (𝓝 0))
    {B : ℝ} (hb : 1 ≤ B) (hr : ∀ᶠ n in atTop, ∀ i, (g n).row i ≤ B) :
    Upper (fun n => (g n).law.total) 1 := by
  intro t ht
  have ht' : 0 < t/3 := by positivity
  have ha := h.axial_upper (line_of_mismatch hm) hb hr
  have hu := hm.const_mul (1+1/(t/3))
  rw [mul_zero] at hu
  filter_upwards [ha _ (show 0 < (t/3)/(1+t/3) by positivity),
    hu.eventually_lt_const ht'] with n hn hh
  have hx := mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+t/3 by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : 1+t/3 ≠ 0)] at hx
  linarith only [hx,hh,(g n).law.total_upper ht']

theorem Control.small_time (h : Control s) (ht : Upper (fun n => (s n).total) 1)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ u n) :
    Tendsto (fun n => (s n).power (u n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro t pt
  have he : 0 < t/3 := by positivity
  obtain ⟨k,hk,hk'⟩ := h.deficit he
  have hl : Tendsto (fun n => (u n*k/2)^2*2) atTop (𝓝 0) := by
    simpa using (((hu.mul_const k).div_const 2).pow 2).mul_const 2
  filter_upwards [hp,hk',ht _ he,ht _ zero_lt_one,hl.eventually_lt_const he] with n hn ha hb hc hd
  have hx := mul_le_mul_of_nonneg_left hc (sq_nonneg (u n*k/2))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [ha,hb,hx,hd,(s n).error_nonneg,(s n).power_le_total (u n),
    (s n).band_power hn k,pt]

theorem Ordered.power_of_mismatch (h : Ordered d g)
    (hm : Tendsto (fun n => (g n).law.mismatch) atTop (𝓝 0))
    {B : ℝ} (hb : 1 ≤ B) (hr : ∀ᶠ n in atTop, ∀ i, (g n).row i ≤ B)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ u n) :
    Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1) :=
  h.control.small_time (h.total_upper hm hb hr) hu hp

end Squeezing.RotationSpectrum
