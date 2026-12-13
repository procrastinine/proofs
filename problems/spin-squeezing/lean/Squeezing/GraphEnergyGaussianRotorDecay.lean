module

public import Squeezing.GraphEnergyGaussianRotorLaw

@[expose] public section

/-!
# Decay of charge oscillations away from the reciprocal lattice

A bounded sine test in the charge Ward identity gives cancellation
at high frequencies. The distance to a reciprocal lattice point is
measured on the circle. This estimate uses the thermal speed bound
and the static order hypotheses alone.
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open Real

def separation (ε t : ℝ) := |2*sin (t*ε/2)|/ε

theorem separation_large {ε T : ℕ → ℝ} (hp : ∀ᶠ i in atTop, 0 < ε i)
    (ht : Tendsto (fun i => |T i|) atTop atTop)
    (he : Tendsto (fun i => T i*ε i) atTop (𝓝 0)) :
    Tendsto (fun i => separation (ε i) (T i)) atTop atTop := by
  have hs := (Real.continuous_sinc.tendsto _).comp (he.div_const 2)
  rw [zero_div,Real.sinc_zero] at hs
  apply tendsto_atTop_mono' _ _ (ht.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hp,hs.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with i hi hh
  have hx : 1/2 ≤ |sinc (T i*ε i/2)| := hh.le.trans (le_abs_self _)
  apply (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq
  rw [←abs_mul,separation,←abs_of_pos hi,←abs_div]
  congr 1
  rw [abs_of_pos hi]
  by_cases h : T i = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (by positivity)]
  field_simp

namespace Gibbs
variable {r ε : ℝ} (g : Gibbs r ε)

theorem test_bound {f : ℝ → ℝ} (hf : ∀ q, |f q| ≤ 1) :
    |g.test f| ≤ g.law.mass + g.law.total := by
  rw [test,Law.mass,Law.total,←Law.avg_add,Law.avg,Law.avg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (g.law.positive i),abs_mul]
  apply mul_le_mul_of_nonneg_left _ (g.law.positive i)
  apply (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans
  nlinarith only [sq_nonneg (|g.law.gap i|-1),sq_abs (g.law.gap i),sq_nonneg (g.law.gap i)]

def oscillation (t φ : ℝ) := ∑ i, g.p i*g.row i*cos (t*g.q i+φ)

theorem oscillation_shift (t φ : ℝ) :
    |2*sin (t*ε/2)*g.oscillation t φ -
      g.difference (fun q => sin (t*q+φ+t*ε/2))| ≤ g.asymmetry := by
  rw [oscillation,difference,asymmetry,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := Real.sin_sub_sin (t*g.q i+φ+t*ε/2) (t*(g.q i-ε)+φ+t*ε/2)
  rw [show (t*g.q i+φ+t*ε/2-(t*(g.q i-ε)+φ+t*ε/2))/2 = t*ε/2 by ring,
    show (t*g.q i+φ+t*ε/2+(t*(g.q i-ε)+φ+t*ε/2))/2 = t*g.q i+φ by ring] at hx
  rw [mul_left_comm (2*sin (t*ε/2)),←hx]
  rw [show g.p i*g.row i*(sin (t*g.q i+φ+t*ε/2) - sin (t*(g.q i-ε)+φ+t*ε/2)) -
      g.p i*(g.row i*sin (t*g.q i+φ+t*ε/2)-g.col i*sin (t*(g.q i-ε)+φ+t*ε/2)) =
      -(g.p i*(g.row i-g.col i)*sin (t*(g.q i-ε)+φ+t*ε/2)) by ring,
    abs_neg,abs_mul,abs_mul,abs_of_nonneg (g.prob i)]
  exact mul_le_of_le_one_right (mul_nonneg (g.prob i) (abs_nonneg _))
    (abs_sin_le_one _)

theorem oscillation_bound (t φ : ℝ) :
    separation ε t * |g.oscillation t φ| ≤
      g.law.mass + g.law.total + r^2*ε*g.gaps + g.asymmetry/ε := by
  let f := fun q => sin (t*q+φ+t*ε/2)
  have hf : ∀ q, |f q| ≤ 1 := fun _ => abs_sin_le_one _
  have h₁ := (g.ward zero_le_one hf)
  have h₂ := g.oscillation_shift t φ
  change |2*sin (t*ε/2)*g.oscillation t φ-g.difference f| ≤ _ at h₂
  have h₃ := mul_le_mul_of_nonneg_left (g.test_bound hf) g.spacing.le
  rw [separation,div_mul_eq_mul_div,←abs_mul,div_le_iff₀ g.spacing,
    add_mul,div_mul_cancel₀ _ g.spacing.ne']
  rw [abs_le] at h₁ h₂ ⊢
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (g.test f)) g.spacing.le
  have h₅ := mul_le_mul_of_nonneg_left (le_abs_self (g.test f)) g.spacing.le
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅]

theorem oscillation_mean (t φ : ℝ) :
    |g.mean (fun q => cos (t*q+φ))-g.oscillation t φ| ≤ g.defect := by
  rw [mean,oscillation,defect,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show g.p i*cos (t*g.q i+φ)-g.p i*g.row i*cos (t*g.q i+φ) =
      -(g.p i*(g.row i-1)*cos (t*g.q i+φ)) by ring,
    abs_neg,abs_mul,abs_mul,abs_of_nonneg (g.prob i)]
  exact mul_le_of_le_one_right (mul_nonneg (g.prob i) (abs_nonneg _)) (abs_cos_le_one _)

end Gibbs

variable {d : Scale} {r : ℝ} {g : ∀ i, Gibbs r (d.step i)} {T : ℕ → ℝ}

theorem Ordered.oscillation_decay (h : Ordered d g)
    (ht : Tendsto (fun i => separation (d.step i) (T i)) atTop atTop) (φ : ℝ) :
    Tendsto (fun i => (g i).mean (fun q => cos (T i*q+φ))) atTop (𝓝 0) := by
  obtain ⟨D,hD,hg⟩ := h.energy
  obtain ⟨M,hM,hm⟩ := h.control.total
  have hx := (((h.mass_limit.add_const M).add ((d.small.const_mul (r^2)).mul_const D)).add
    h.comm).div_atTop ht
  have hu := h.radius.add hx
  rw [add_zero] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hu
  filter_upwards [hg,hm,ht.eventually (eventually_gt_atTop 0)] with i hi hh hp
  have htri := abs_sub_le ((g i).mean (fun q => cos (T i*q+φ)))
    ((g i).oscillation (T i) φ) (0:ℝ)
  simp only [sub_zero] at htri
  apply htri.trans
  apply add_le_add ((g i).oscillation_mean _ _)
  rw [le_div_iff₀' hp]
  have hd := d.pos i
  linarith only [(g i).oscillation_bound (T i) φ,hh,
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ r^2*d.step i)]

end Squeezing.RotationSpectrum
