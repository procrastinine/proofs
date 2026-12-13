module

public import Squeezing.PolarizationCrossover
public import Squeezing.DiffuseScoreFloor

@[expose] public section

/-!
# Upper bounds on gain including when the mean spin vanishes
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {m : ℕ} {σ : Op (m+2)} {b t r C d e W y z u q : ℝ}
variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K : ℝ}

/-- Every physical readout has inverse cost at most this number.
This includes times with zero signal, at which there is no witness. -/
def GainBound {N : ℕ} (σ : Op N) (d : ℝ) := ∀ q, Witness σ q → 1 ≤ q*d

theorem from_det (h : Centered σ) (hd : magnetization σ^2 * (1+cross σ^2) ≤ d*spinDet σ)
    (hD : d + magnetization σ^2 ≤ e) : GainBound σ e := by
  intro a hw
  have hs := (h.plane.mp hw).1
  have ha := h.witness_nonnegative hw
  have ht := h.trial_positive hs
  have hb : 1 ≤ d * trialCost σ := by
    apply le_of_mul_le_mul_right _ (show 0 < magnetization σ^2*(1+cross σ^2) by positivity)
    rw [one_mul,mul_assoc,Centered.trial_identity hs]
    exact hd
  have hh := h.lower hw
  rw [div_le_iff₀ (by positivity)] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD ha)
  apply le_of_mul_le_mul_right _ ht
  linear_combination hh + a * hb

theorem GainBound.mono {N : ℕ} {σ : Op N} (h : Centered σ) (hg : GainBound σ d) (he : d ≤ e) :
    GainBound σ e := fun _ hw => (hg _ hw).trans (mul_le_mul_of_nonneg_left he
      (h.witness_nonnegative hw))

theorem score_bound (h : Centered σ) (hs : magnetization σ^2 ≤ b^2*spinDet σ)
    (hh : b^2 + (b*cross σ)^2 + magnetization σ^2 ≤ e) : GainBound σ e := by
  apply from_det h _ hh
  rw [mul_pow,←mul_one_add]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

theorem small_prediction (h : Centered σ) (hs : magnetization σ^2 ≤ b^2 * spinDet σ)
    (hb : 0 ≤ b) (hw : 1 ≤ W) (hW : b*W ≤ z) (hz : z ≤ 1)
    (hm : |magnetization σ| *W ≤ z) (ht : |cross σ| ≤ (q+z)*W)
    (hq : q ≤ 1) : GainBound σ (6*z^2) := by
  have hw' := zero_lt_one.trans_le hw
  have hl := (le_mul_of_one_le_right hb hw).trans hW
  have ha := (le_mul_of_one_le_right (abs_nonneg _) hw).trans hm
  have hu : |b*cross σ| ≤ 2*z := by
    rw [abs_mul,abs_of_nonneg hb]
    calc
      _ ≤ b*((q+z)*W) := mul_le_mul_of_nonneg_left ht hb
      _ = (q+z)*(b*W) := by ring
      _ ≤ 2*(b*W) := mul_le_mul_of_nonneg_right (by linarith only [hq,hz]) (by positivity)
      _ ≤ _ := by gcongr
  have hx := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hx hy
  apply score_bound h hs
  linarith only [hx,hy,pow_le_pow_left₀ hb hl 2]

theorem large_prediction (h : Centered σ) (hw : 1 ≤ W) (hz : z ≤ 1)
    (hm : |magnetization σ| *W ≤ z) (ht : |cross σ| ≤ (q+z)*W)
    (hq : 1 ≤ q) (hd : 0 < d) (hv : d*q ≤ Real.sqrt (spinDet σ)) :
    GainBound σ ((1+5/d^2)*z^2) := by
  have hw' := zero_lt_one.trans_le hw
  have ha := (le_mul_of_one_le_right (abs_nonneg _) hw).trans hm
  have hq' := zero_lt_one.trans_le hq
  have hz' := (abs_nonneg _).trans ha
  have hu : |magnetization σ*cross σ| ≤ 2*z*q := by
    rw [abs_mul]
    calc
      _ ≤ |magnetization σ| *((q+z)*W) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = (|magnetization σ| *W)*(q+z) := by ring
      _ ≤ (|magnetization σ| *W)*(2*q) :=
        mul_le_mul_of_nonneg_left (by linarith only [hq,hz]) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)
  have hx := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hh := pow_le_pow_left₀ (show 0 ≤ d*q by positivity) hv 2
  rw [sq_abs] at hx hy
  rw [Real.sq_sqrt h.det_nonnegative] at hh
  apply from_det (d:=5/d^2*z^2) h
  · calc
      _ ≤ 5*z^2*q^2 := by
        have hh' := pow_le_pow_left₀ (abs_nonneg _) (ha.trans (le_mul_of_one_le_right hz' hq)) 2
        rw [sq_abs] at hh'
        linarith only [hy,hh']
      _ = 5/d^2*z^2*(d*q)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  linarith only [hx]

end Squeezing.Polarization
