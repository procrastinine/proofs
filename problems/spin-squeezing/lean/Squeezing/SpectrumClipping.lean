module

public import Squeezing.SpectrumBalance

@[expose] public section

/-!
# Truncated linear response and susceptibility at finite volume
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology


theorem clip_lip {x y : ℝ} (k : ℝ) (h : y ≤ x) :
    0 ≤ clip k x - clip k y ∧ clip k x - clip k y ≤ x-y := by
  constructor
  · exact sub_nonneg.mpr <| min_le_min_left _ <| max_le_max le_rfl h
  · unfold clip
    simp only [min_def,max_def]
    split_ifs <;> linarith

namespace Gibbs

variable {r ε : ℝ} (g : Gibbs r ε)

theorem clipped_slope {k : ℝ} (hk : 1 ≤ k) (he : ε ≤ 1/2) (hε : 0 < ε) (x : ℝ) :
    ε - 4*ε/k^2*x^2 ≤ clip k x - clip k (x-ε) := by
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rcases le_total |x| (k/2) with hx|hx
  · have hs := abs_le.mp hx
    rw [clip_id (hx.trans (by linarith)),clip_id (show |x-ε| ≤ k from
      abs_le.mpr ⟨by linarith,by linarith⟩)]
    linarith only [show 0 ≤ 4*ε/k^2*x^2 by positivity]
  have hu := pow_le_pow_left₀ (show 0 ≤ k/2 by positivity) hx 2
  rw [sq_abs] at hu
  have hh : ε ≤ 4*ε/k^2*x^2 := by
    field_simp
    linear_combination 4*hu
  exact (sub_nonpos.mpr hh).trans (clip_lip k (show x-ε ≤ x by linarith)).1

theorem slope_row {k : ℝ} (hk : 1 ≤ k) (he : ε ≤ 1/2) (hε : 0 < ε)
    (x a b : ℝ) :
    ε - 4*ε/k^2*x^2 - ε*|a-1| - k*|a-b| ≤
        a*clip k x - b*clip k (x-ε) := by
  have hd := clip_lip k (show x-ε ≤ x by linarith)
  have ha : - (ε*|a-1|) ≤ (a-1)*(clip k x-clip k (x-ε)) := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul,abs_of_nonneg hd.1,mul_comm ε]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hd.2]) (abs_nonneg _))
  have hb : - (k*|a-b|) ≤ (a-b)*clip k (x-ε) := by
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul,mul_comm k]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (abs_clip (by linarith) _) (abs_nonneg _))
  linarith only [ha,hb,clipped_slope hk he hε x]

theorem clipped_difference {k : ℝ} (hk : 1 ≤ k) (he : ε ≤ 1/2) :
    ε - 4*ε/k^2*g.moment - ε*g.defect - k*g.asymmetry ≤ g.difference (clip k) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
    (slope_row hk he g.spacing (g.q i) (g.row i) (g.col i)) (g.prob i)
  simp only [mul_sub,Finset.sum_sub_distrib] at hh
  unfold difference moment defect asymmetry
  rw [←Finset.sum_mul, g.sum, one_mul] at hh
  simp only [Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  simpa only [mul_left_comm] using hh

theorem clipped_lower {k : ℝ} (hk : 1 ≤ k) (he : ε ≤ 1/2) :
    1 - 4/k^2*g.moment - g.defect - k*(g.asymmetry/ε) - k*r^2*ε*g.gaps ≤
        g.law.cross k := by
  have hp : 0 ≤ k := by linarith
  have hh := (abs_le.mp (g.ward hp (abs_clip hp))).1
  change _ ≤ g.test (clip k)
  have hε := g.spacing
  apply (mul_le_mul_iff_right₀ hε).mp
  rw [show ε*(1-4/k^2*g.moment-g.defect-k*(g.asymmetry/ε)-k*r^2*ε*g.gaps) =
        ε - 4*ε/k^2*g.moment - ε*g.defect - k*g.asymmetry - k*(r*ε)^2*g.gaps by
          field_simp]
  linarith only [hh,g.clipped_difference hk he]

theorem mass_bound : g.law.mass ≤ r*(1+g.defect) := by
  rw [Law.mass,g.charge_avg (fun _ => 1)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (le_abs_self (g.row i-1)) (g.prob i)
  simp only [mul_sub,Finset.sum_sub_distrib,mul_one,g.sum] at hh
  rw [show ∑ i, r*g.p i*g.row i*1 = r*(∑ i, g.p i*g.row i) by
        simp only [Finset.mul_sum,mul_one,mul_assoc]]
  exact mul_le_mul_of_nonneg_left (by unfold defect; linarith) g.scale.le

theorem capped_bound {k : ℝ} (hk : 0 ≤ k) :
    g.law.capped k ≤ r*g.moment + (r*k^2)*g.defect := by
  rw [Law.capped,g.charge_avg (fun q => (clip k q)^2),moment,defect,Finset.mul_sum,
     Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_clip hk (g.q i)) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (clip_le (g.q i) k hk) 2
  rw [sq_abs] at h1
  rw [sq_abs,sq_abs] at h2
  have h3 := mul_le_mul (le_abs_self (g.row i-1)) h1 (sq_nonneg _) (abs_nonneg _)
  have hp := mul_nonneg g.scale.le (g.prob i)
  linear_combination (r*g.p i)*h3 + (r*g.p i)*h2

end Gibbs

end Squeezing.RotationSpectrum
