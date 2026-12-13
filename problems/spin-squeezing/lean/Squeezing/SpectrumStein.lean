module

public import Squeezing.SpectrumRegression
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-!
# An integration by parts identity for the limiting charge
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

structure Test (f f' : ℝ → ℝ) (T : ℝ) : Prop where
  bounded : ∀ x, |f x| ≤ 1
  diff : ∀ x, HasDerivAt f (f' x) x
  bound : ∀ x, |f' x| ≤ T
  lip : ∀ x y, |f' x-f' y| ≤ T^2*|x-y|

variable {f f' : ℝ → ℝ} {T r ε : ℝ}

theorem Test.slope (h : Test f f' T) (x : ℝ) (he : 0 < ε) :
    |(f x-f (x-ε))/ε| ≤ T ∧ |(f x-f (x-ε))/ε - f' x| ≤ T^2*ε := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (h.diff x).continuousAt)
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope f f' (show x-ε<x by linarith)
    hc.continuousOn (fun x _ => h.diff x)
  rw [show x-(x-ε)=ε by ring] at hd
  rw [←hd]
  exact ⟨h.bound _,(h.lip y x).trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩) (sq_nonneg _))⟩

namespace Gibbs

variable (g : Gibbs r ε)

theorem local_test (h : Test f f' T) (x a b : ℝ) (he : 0 < ε) :
    |(a*f x-b*f (x-ε))/ε-f' x| ≤ T^2*ε + T*|a-1| + |a-b|/ε := by
  obtain ⟨hv,hl⟩ := h.slope x he
  rw [show (a*f x-b*f (x-ε))/ε-f' x =
      ((f x-f (x-ε))/ε-f' x) + (f x-f (x-ε))/ε*(a-1) + (a-b)*f (x-ε)/ε by
       field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos he,abs_mul]
  refine add_le_add ((abs_add_le _ _).trans (add_le_add hl ?_)) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (h.bounded _)) he.le

theorem differential (h : Test f f' T) :
    |g.difference f/ε - g.mean f'| ≤ T^2*ε+T*g.defect+g.asymmetry/ε := by
  rw [difference,mean,Finset.sum_div,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i, g.p i*(T^2*ε+T*|g.row i-1|+|g.row i-g.col i|/ε))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_inv,mul_assoc,←div_eq_mul_inv,←mul_sub,abs_mul,abs_of_nonneg (g.prob i)]
    exact mul_le_mul_of_nonneg_left (local_test h _ _ _ g.spacing) (g.prob i)
  simp only [mul_add,Finset.sum_add_distrib,←mul_div_assoc,←Finset.sum_div,←Finset.sum_mul]
  rw [g.sum,one_mul,defect,asymmetry,Finset.mul_sum]
  simp only [mul_left_comm, le_refl]

theorem stein (h : Test f f' T) :
    |g.test f - g.mean f'| ≤ r^2*ε*g.gaps+(T^2*ε+T*g.defect+g.asymmetry/ε) := by
  apply (abs_sub_le _ (g.difference f/ε) _).trans
  refine add_le_add ?_ (g.differential h)
  have hd := g.ward zero_le_one h.bounded
  have hp := g.spacing
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [show ε*|g.test f-g.difference f/ε| = |ε*g.test f-g.difference f| by
         calc
           _ = |ε * (g.test f-g.difference f/ε)| := by rw [abs_mul,abs_of_pos hp]
           _ = _ := by rw [mul_sub,mul_div_cancel₀ _ hp.ne']]
  convert hd using 1
  ring

end Gibbs

namespace Ordered

variable {d : Scale} {g : ∀ n, Gibbs r (d.step n)}

theorem first_error (h : Ordered d g) (hl : Line (fun n => (g n).law))
    (F : ℕ → ℝ → ℝ) (hf : ∀ n x, |F n x| ≤ 1) :
    Tendsto (fun n => (g n).test (F n) - (g n).first (F n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.control.total
  obtain ⟨D,_,hD⟩ := h.control.mass
  rw [Metric.tendsto_nhds]
  intro η he
  let k := max 1 ((2*C+D+2)/(η/2)) + 1
  have hk : 1 ≤ k := by
    unfold k
    linarith only [le_max_left 1 ((2*C+D+2)/(η/2))]
  have hp : 0 < k := by linarith
  have hu : (2*C+D+2)/k < η/2 := by
    rw [div_lt_iff₀ hp,mul_comm (η/2) k,←div_lt_iff₀ (half_pos he)]
    unfold k
    linarith only [le_max_right 1 ((2*C+D+2)/(η/2))]
  have hw : Tendsto (fun n => k^3*(g n).law.error+(r*k)*(g n).defect) atTop (𝓝 0) := by
    unfold Line at hl
    simpa using (hl.const_mul (k^3)).add (h.radius.const_mul (r*k))
  filter_upwards [hC,hD,h.variance.eventually_lt_const one_lt_two,
      hw.eventually_lt_const (half_pos he)] with n hn hd hv ha
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt ((abs_sub_le _ ((g n).clipped k (F n)) _).trans
      (add_le_add ((g n).first_clip (hf n) hk) ((g n).clip_mean (hf n) hp)))
  have hh : 2/k*(g n).law.total + 1/k*(g n).law.mass + 1/k*(r*(g n).moment) ≤
      (2*C+D+2)/k := by
    linear_combination (2/k)*hn + (1/k)*hd + (1/k)*hv.le
  linarith only [hh,hu,ha]

theorem stein (h : Ordered d g) (hl : Line (fun n => (g n).law))
    {F F' : ℕ → ℝ → ℝ} (hf : ∀ n, Test (F n) (F' n) T) :
    Tendsto (fun n => (g n).mean (F' n) - (g n).first (F n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.energy
  have hh := h.first_error hl F (fun n => (hf n).bounded)
  have hd : Tendsto (fun n => r^2*d.step n*C + (T^2*d.step n+T*(g n).defect+
      (g n).asymmetry/d.step n)) atTop (𝓝 0) := by
    simpa using ((d.small.const_mul (r^2)).mul_const C).add
      (((d.small.const_mul (T^2)).add (h.radius.const_mul T)).add h.comm)
  rw [Metric.tendsto_nhds]
  intro η he
  filter_upwards [hC,hd.eventually_lt_const (half_pos he),
    (Metric.tendsto_nhds.mp hh) _ (half_pos he)] with n hn hdn hsn
  rw [Real.dist_eq,sub_zero] at hsn ⊢
  apply lt_of_le_of_lt (abs_sub_le _ ((g n).test (F n)) _)
  rw [abs_sub_comm ((g n).mean _)]
  have hp := d.pos n
  linarith only [(g n).stein (hf n),hdn,hsn,mul_le_mul_of_nonneg_left hn
    (show 0 ≤ r^2*d.step n by positivity)]

end Ordered

end Squeezing.RotationSpectrum
