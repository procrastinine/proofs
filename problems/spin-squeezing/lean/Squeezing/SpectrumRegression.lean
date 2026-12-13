module

public import Squeezing.SpectrumGibbs

@[expose] public section

/-!
# Predicting the energy step from the charge at saturation
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


theorem clip_dist {b z q : ℝ} (h : |z| ≤ b) : |z-clip b q| ≤ |z-q| := by
  rcases (abs_le.mp h) with ⟨h1,h2⟩
  rcases le_total q (-b) with hq|hq
  · rw [clip,max_eq_left hq,min_eq_right (by linarith),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  rcases le_total q b with hb|hb
  · rw [clip_id (abs_le.mpr ⟨hq,hb⟩)]
  rw [clip,max_eq_right hq,min_eq_left hb,abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  linarith

theorem clip_error {k : ℝ} (hk : 1 ≤ k) (q z : ℝ) :
    |z-clip k q| ≤ 2/k*z^2 + 1/k*1 + k^3*loss (z-q) := by
  have hp : 0 < k := by linarith
  have hu : 0 ≤ loss (z-q) := le_min zero_le_one (sq_nonneg _)
  have hq := (abs_sub z (clip k q)).trans (add_le_add le_rfl (abs_clip hp.le q))
  by_cases hz : |z| ≤ k
  · rw [add_assoc]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [loss]
    rcases le_total 1 ((z-q)^2) with hh|hh
    · rw [min_eq_left hh]
      have hd : 2*k ≤ 1/k + k^3 := by
        field_simp
        nlinarith [sq_nonneg (k^2-1)]
      linarith only [hq,hz,hd]
    rw [min_eq_right hh]
    apply (clip_dist hz).trans
    have hd : |z-q| ≤ 1/k + k*(z-q)^2 := by
      field_simp
      nlinarith [sq_nonneg (1-k*|z-q|),sq_abs (z-q),abs_nonneg (z-q),
        show (k*|z-q|)^2=k^2*(z-q)^2 by rw [mul_pow,sq_abs]]
    rw [mul_one]
    exact hd.trans (add_le_add le_rfl <| mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg (show 0 ≤ k^2-1 by nlinarith) hp.le]) (sq_nonneg _))
  have hz' := le_of_not_ge hz
  have hl : 2*|z| ≤ 2/k*z^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,←sq_abs z]
    linear_combination 2 * |z| * hz'
  linarith only [hq,hz',hl,show 0 ≤ 1/k by positivity,
    mul_nonneg (pow_nonneg hp.le 3) hu]

theorem clipped_tail {k : ℝ} (hk : 0 < k) (q : ℝ) : |q-clip k q| ≤ (1/k)*q^2 := by
  rcases le_total |q| k with h|h
  · rw [clip_id h,sub_self,abs_zero]
    positivity
  have hd : |q| ≤ 1/k*q^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hk,←sq_abs q]
    linear_combination |q| * h
  apply le_trans _ hd
  rw [clip,max_def,min_def]
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq] at *
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  rw [abs_of_nonpos hq] at *
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

namespace Gibbs

variable {r ε : ℝ} (g : Gibbs r ε)

def mean (f : ℝ → ℝ) := ∑ i, g.p i * f (g.q i)
def first (f : ℝ → ℝ) := r*g.mean (fun q => q*f q)
def clipped (k : ℝ) (f : ℝ → ℝ) := g.law.avg
  (fun i => clip k (g.law.charge i) * f (g.law.charge i))

theorem first_clip {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) {k : ℝ} (hk : 1 ≤ k) :
    |g.test f - g.clipped k f| ≤ 2/k*g.law.total + 1/k*g.law.mass + k^3*g.law.error := by
  unfold test clipped Law.total Law.mass Law.error
  rw [←Law.avg_mul,←Law.avg_mul,←Law.avg_add,←Law.avg_mul,←Law.avg_add]
  unfold Law.avg
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_of_nonneg (g.law.positive i),abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans
    (clip_error hk _ _)) (g.law.positive i)

theorem clip_mean {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) {k : ℝ} (hk : 0 < k) :
    |g.clipped k f-g.first f| ≤ (1/k)*(r*g.moment)+(r*k)*g.defect := by
  rw [clipped,g.charge_avg (fun q => clip k q * f q),first,mean,defect,moment,
      Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      Finset.mul_sum,←Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := abs_clip hk.le (g.q i)
  have he : |g.row i * clip k (g.q i)-g.q i| ≤ 1/k*g.q i^2+k*|g.row i-1| := by
    rw [show g.row i*clip k (g.q i)-g.q i =
      -(g.q i-clip k (g.q i)) + clip k (g.q i)*(g.row i-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul]
    exact add_le_add (clipped_tail hk _) (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  rw [show r*g.p i*g.row i*(clip k (g.q i)*f (g.q i))-r*(g.p i*(g.q i*f (g.q i))) =
    (r*g.p i)*((g.row i*clip k (g.q i)-g.q i)*f (g.q i)) by ring]
  have hp := mul_nonneg g.scale.le (g.prob i)
  rw [abs_mul,abs_of_nonneg hp,abs_mul]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans he) hp).trans_eq
  ring

end Gibbs

end Squeezing.RotationSpectrum
