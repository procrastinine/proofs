module

public import Quench.Response.FilteredBands

/-!
# High frequencies from the response at one site

Above the microscopic scale, a Hölder bound at the origin controls
the total filtered mass. We combine this bound with exponential decay
at large separations by taking their geometric mean. The same array of
blocks then yields a summable estimate in the successive high-frequency
bands. Any positive Hölder exponent suffices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal

namespace Quench

def OriginBound (ν : Measure Lab) (n R D b a : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1/R → ‖labResponse ν 0 t‖ ≤ D * n^b * (R* |t|)^a

def highRatio (a : ℝ) := (2:ℝ)^(-a/2)

def highConstant (v b D B c V : ℝ) := 128 *
  blockConstant v b (D*v^b) (D+B) (c/4) (blockSpacing V)

theorem highRatio_pos (a : ℝ) : 0 < highRatio a := by unfold highRatio; positivity

theorem highRatio_lt_one {a : ℝ} (ha : 0 < a) : highRatio a < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem highRatio_sq (a : ℝ) (r : ℕ) :
    (highRatio a ^ r)^2 = (1/(2:ℝ)^r)^a := by
  rw [highRatio,pow_right_comm,← Real.rpow_two,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show (-a/2)*2 = -a by ring,← dyadic_power,Real.rpow_neg (by positivity),
    one_div,Real.inv_rpow (by positivity)]

variable {ν : Measure Lab} [IsFiniteMeasure ν] {a M L n R D b B c V v : ℝ}

theorem spatialCoefficient_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℝ) :
    ‖spatialCoefficient μ n 0‖ = μ.real univ := by
  simp [spatialCoefficient,wave,integral_const,Real.norm_of_nonneg measureReal_nonneg]

theorem spatialCoefficient_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℝ) (j : ℤ) :
    ‖spatialCoefficient μ n j‖ ≤ μ.real univ := by
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ =>
    (norm_wave _ _).le)).trans_eq (one_mul _)

theorem highBand_ge (hR : 0 < R) (r : ℕ) : R ≤ R*2^r :=
  le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))

theorem OriginBound.high_mass (h : OriginBound ν n R D b a)
    (hp : Passive ν) (hn : 0 < n) (hR : 0 < R) (hD : 0 ≤ D) (ha : 0 < a) (r : ℕ) :
    (clockSpectrum ν (R*2^r)).real univ ≤ D*n^b*(highRatio a^r)^2 := by
  have hL := hR.trans_le (highBand_ge hR r)
  have := clockSpectrum_finite ν hL
  rw [← spatialCoefficient_zero _ n,highRatio_sq]
  apply clock_coefficient_bound hp hL n 0
  intro t ht
  rw [Int.cast_zero,zero_div]
  refine (h _ (ht.trans (one_div_le_one_div_of_le hR (highBand_ge hR r)))).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ ha.le) (by positivity)
  exact (mul_le_mul_of_nonneg_left ht hR.le).trans_eq (by field_simp)

theorem highConstant_nonneg (hv : 0 < v) (b : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hc : 0 < c) (V : ℝ) : 0 ≤ highConstant v b D B c V :=
  mul_nonneg (by norm_num) (blockConstant_nonneg hv b (by positivity) (add_nonneg hD hB)
    (by positivity) _)

private theorem combine_decay {z u w t : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (h₁ : z ≤ D*t*u^2) (h₂ : z ≤ B*t*w^2) :
    z ≤ ((D+B)*u) * t * w := by
  rcases le_total u w with h | h
  · refine h₁.trans ?_
    rw [sq,← mul_assoc (D*t)]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D*t*u)).trans
      (by rw [mul_right_comm D t u];gcongr; exact le_add_of_nonneg_right hB)
  · refine h₂.trans ?_
    calc
      _ = B*w*t*w := by ring
      _ ≤ _ := by gcongr;exact le_add_of_nonneg_left hD

theorem Propagation.high_blocks (h : Propagation ν (v*R) B b c V)
    (hp : Passive ν) (hv : 0 < v) (hR : 0 < R)
    (ho : OriginBound ν (v*R) R D b a) (hD : 0 ≤ D) (ha : 0 < a) (r : ℕ) :
    BlockEstimates (clockSpectrum ν (R*2^r)) (v*R) R b
      (D*v^b*(highRatio a^r)) ((D+B)*(highRatio a^r)) (c/4)
      (blockSpacing V) (blockLength (v*R) R) := by
  let μ := clockSpectrum ν (R*2^r)
  let m := blockLength (v*R) R
  have hL := hR.trans_le (highBand_ge hR r)
  have : IsFiniteMeasure μ := clockSpectrum_finite ν hL
  have ht : 0 ≤ highRatio a^r := pow_nonneg (highRatio_pos _).le _
  have ht' : highRatio a^r ≤ 1 :=
    pow_le_one₀ (highRatio_pos _).le (highRatio_lt_one ha).le
  have hm := ho.high_mass hp h.scale hR hD ha r
  constructor
  · intro k
    have hi : (∫ p, blockSquare (v*R) k m p ∂μ) ≤ μ.real univ * (m:ℝ)^2 := by
      rw [← smul_eq_mul (μ.real univ),← integral_const]
      refine integral_mono (siteSquare_integrable _ _ _ _) (integrable_const _) (fun p => ?_)
      simpa only [Finset.card_range,blockSquare] using
        siteSquare_upper (v*R) k (Finset.range m) (fun j => (j:ℤ)) p
    refine hi.trans (mul_le_mul_of_nonneg_right (hm.trans ?_) (sq_nonneg _))
    rw [Real.mul_rpow hv.le hR.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht ht' (by norm_num : 2 ≠ 0))
      (by positivity)).trans_eq (by ring)
  intro j hj
  have h₁ := (spatialCoefficient_mass μ (v*R) j).trans hm
  have h₂ := h.separate hp hR (highBand_ge hR r) hj
  rw [show -(c/2)* |(j:ℝ)| = -(c/4)* |(j:ℝ)| + -(c/4)* |(j:ℝ)| by ring,
    Real.exp_add, ← sq] at h₂
  exact combine_decay ht (Real.exp_pos _).le (by positivity) hD h.amplitude h₁ h₂

theorem Propagation.high_band (h : Propagation ν (v*R) B b c V)
    (hp : Passive ν) (hv : 0 < v) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (ho : OriginBound ν (v*R) R D b a) (hD : 0 ≤ D) (ha : 0 < a) (k : ℝ) (r : ℕ) :
    ν (band Prod.snd (R*2^r) ∩ strip k) ≤
      ENNReal.ofReal (highConstant v b D B c V * R^(b-1) * highRatio a^r) := by
  have hr := zero_lt_one.trans_le hR
  have ht := highRatio_pos a
  have hB := h.amplitude
  have hc := h.rate
  refine (filtered_band hp h.scale hv hR (by field_simp; exact le_rfl)
    (hR.trans (highBand_ge hr r)) hb (by positivity) (by positivity)
    (by positivity) (h.high_blocks hp hv hr ho hD ha r) k).trans_eq ?_
  congr 1
  unfold highConstant blockConstant
  ring

theorem Propagation.terminal (h : Propagation ν (v*R) B b c V)
    (hp : Passive ν) (hv : 0 < v) (hR : 1 ≤ R) (hb : 0 ≤ b)
    (ho : OriginBound ν (v*R) R D b a) (hD : 0 ≤ D) (ha : 0 < a) (k : ℝ) :
    ν (outer Prod.snd R ∩ strip k) ≤ ENNReal.ofReal
      (highConstant v b D B c V * (1-highRatio a)⁻¹ * R^(b-1)) := by
  let e := fun q : Lab => q.2/R
  have hr := zero_lt_one.trans_le hR
  have hC := highConstant_nonneg hv b hD h.amplitude h.rate V
  have he (r : ℕ) : band e (2^r) = band Prod.snd (R*2^r) := by
    ext q
    simp only [band,e,mem_ofPred_eq,abs_div,abs_of_pos hr,le_div_iff₀ hr,div_le_iff₀ hr]
    ring_nf
  have h₁ := geometric_tail (σ := ν) (e := e) (S := strip k)
    (by positivity : 0 ≤ highConstant v b D B c V * R^(b-1))
    (highRatio_pos a).le (highRatio_lt_one ha)
    (fun r => by rw [he];exact h.high_band hp hv hR hb ho hD ha k r) 0
  have he' : outer e 1 = outer Prod.snd R := by
    ext q
    simp only [outer,e,mem_ofPred_eq,abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul]
  rw [pow_zero,he',pow_zero,mul_one,mul_right_comm] at h₁
  exact h₁

end Quench
end
