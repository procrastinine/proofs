module

public import Quench.Response.TimeAverage

/-!
# Main frequency bands

For a band from M to 2M the time test uses only |T| ≤ 1/M. Distant
blocks therefore see exponentially small correlations. On a single
block of about n/M sites the equal-time row gives the required bound.
Alternatively the local heat measurements control the total filtered
mass, which is sufficient for the same estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal

namespace Quench

def clockSpectrum (ν : Measure Lab) (M : ℝ) := filtered ν (clockFilter M)

def blockSpacing (V : ℝ) : ℕ := ⌈2*V⌉₊ + 2

def BandBlockBound (ν : Measure Lab) (n R D b : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ R → ∀ k,
    (∫ p, blockSquare n k (blockLength n M) p ∂clockSpectrum ν M) ≤
      D * M^b * (blockLength n M:ℝ)^2

variable {ν : Measure Lab} [IsFiniteMeasure ν] {M L n R D b B c V v : ℝ}

theorem blockSpacing_min (V : ℝ) : 2 ≤ blockSpacing V := Nat.le_add_left _ _

theorem blockSpacing_velocity (V : ℝ) : 2*V ≤ (blockSpacing V : ℝ) - 1 := by
  unfold blockSpacing
  push_cast
  linarith [Nat.le_ceil (2*V)]

theorem clockSpectrum_finite (ν : Measure Lab) [IsFiniteMeasure ν] (hM : 0 < M) :
    IsFiniteMeasure (clockSpectrum ν M) := (clockFilter_odd hM).finite

theorem RowBound.bandBlockBound (h : RowBound ν n D b) (hu : b < 1) (hv : Passive ν)
    (R : ℝ) : BandBlockBound ν n R (4*D/(1-b)) b := by
  intro M hM _ k
  have he := (clockFilter_odd (zero_lt_one.trans_le hM)).block hv
    (fun E => (le_abs_self _).trans (clockFilter_norm M E)) n k (blockLength n M)
  rw [one_mul] at he
  exact he.trans ((add_le_add (h.block_scaled hu k hM)
    (h.block_scaled hu (-k) hM)).trans_eq (by ring))

theorem MarginalGrowth.bandBlockBound {νs : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (νs i)]
    (h : MarginalGrowth νs Prod.snd D b) (hD : 0 ≤ D) (hb : b < 2) {i : ℕ}
    (hv : Passive (νs i)) (n R : ℝ) : BandBlockBound (νs i) n R (clockConstant D b) b := by
  intro M hM _ k
  exact ((clockFilter_odd (zero_lt_one.trans_le hM)).mass_block hv n k (blockLength n M)).trans
    (mul_le_mul_of_nonneg_right (h.clock_mass hD hb i hM) (sq_nonneg _))

theorem Propagation.separate (h : Propagation ν n B b c V) (hp : Passive ν)
    (hM : 0 < M) (hl : M ≤ L) {j : ℤ}
    (hj : ((blockSpacing V:ℝ)-1) * blockLength n M ≤ |(j:ℝ)|) :
    ‖spatialCoefficient (clockSpectrum ν L) n j‖ ≤ B * n^b * Real.exp (-(c/2) * |(j:ℝ)|) := by
  have hn := h.scale
  have hs := h.speed
  have hB := h.amplitude
  have hc := h.rate
  refine clock_coefficient_bound hp (hM.trans_le hl) n j (fun t ht => ?_)
  have he : 2*V*n* |t| ≤ |(j:ℝ)| := by
    have ht' := ht.trans (one_div_le_one_div_of_le hM hl)
    have hnm : n * |t| ≤ n/M :=
      (mul_le_mul_of_nonneg_left ht' hn.le).trans_eq (by ring)
    rw [mul_assoc]
    exact (mul_le_mul (blockSpacing_velocity V) (hnm.trans (blockLength_lower n M))
      (by positivity) (by linarith [blockSpacing_velocity V])).trans hj
  refine (h.bound j t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith [mul_le_mul_of_nonneg_left he hc.le]

theorem clock_dominates (hp : Passive ν) (hl : 1 ≤ L) (k : ℝ) :
    ν (band Prod.snd L ∩ strip k) ≤
      ENNReal.ofReal (128 * (clockSpectrum ν L).real (momentumInterval k 1)) := by
  have hL := zero_lt_one.trans_le hl
  have hs : MeasurableSet (strip k) := measurableSet_le (by fun_prop) measurable_const
  have h := (clockFilter_odd hL).dominates hp ((band_measurable continuous_snd L).inter hs)
    (fun q hq => hl.trans hq.1.1) (by norm_num : (0:ℝ) < 1/64)
    (fun q hq => clockFilter_lower hL hq.1.1 hq.1.2) (k := k) inter_subset_right
  rw [show (2:ℝ)/(1/64) = 128 by norm_num] at h
  exact h

theorem filtered_band (hp : Passive ν)
    (hn : 0 < n) (hv : 0 < v) (hM : 1 ≤ M) (hr : M ≤ n/v) (hl : 1 ≤ L)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hc : 0 < c)
    (h : BlockEstimates (clockSpectrum ν L) n M b D B c (blockSpacing V) (blockLength n M))
    (k : ℝ) :
    ν (band Prod.snd L ∩ strip k) ≤ ENNReal.ofReal
      (128 * blockConstant v b D B c (blockSpacing V) * M^(b-1)) := by
  have := clockSpectrum_finite ν (zero_lt_one.trans_le hl)
  refine (clock_dominates hp hl k).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.unit hn hv hM hr hb hD hB hc (blockSpacing_min _) k) (by norm_num)

theorem Propagation.main_band (h : Propagation ν n B b c V) (hp : Passive ν)
    (hv : 0 < v) (hr : R ≤ n/v) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hd : BandBlockBound ν n R D b) (hM : 1 ≤ M) (hm : M ≤ R) (k : ℝ) :
    ν (band Prod.snd M ∩ strip k) ≤ ENNReal.ofReal
      (128 * blockConstant v b D B (c/2) (blockSpacing V) * M^(b-1)) :=
  filtered_band hp h.scale hv hM (hm.trans hr) hM hb hD h.amplitude (half_pos h.rate)
    ⟨hd _ hM hm,fun _ hj => h.separate hp (zero_lt_one.trans_le hM) le_rfl hj⟩ k

end Quench
end
