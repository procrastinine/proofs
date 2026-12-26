import Kpz.Profile.WaveFrequencyMoving

/-!
# Uniform mass of a moving frequency band

Subtracting two tail estimates recovers the mass of a multiplicative
band. The two endpoints can both tend to zero with momentum. If they
remain well above the three-halves scale, the leading coefficient is
independent of the path by which the endpoints approach zero.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

open Optical

namespace Frequency

variable {v a C η : ℝ}

lemma band_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : 1 ≤ a) (hv : 0 < v) :
    μ.real {w | v < |w| ∧ |w| ≤ a*v} = tail μ v - tail μ (a*v) := by
  have hs : {w : ℝ | a*v < |w|} ⊆ {w | v < |w|} :=
    fun _ hw => lt_of_le_of_lt (le_mul_of_one_le_left hv.le ha) hw
  rw [tail,tail,← measureReal_sdiff hs (measurableSet_lt measurable_const continuous_abs.measurable)]
  congr 1
  ext x
  simp

lemma scaled_band_error {x y D B : ℝ} (ha : 1 ≤ a) (hv : 0 < v)
    (hx : |v^(4/3:ℝ)*x-D| ≤ B) (hy : |(a*v)^(4/3:ℝ)*y-D| ≤ C) :
    |v^(4/3:ℝ)*(x-y)-D*(1-a^(-4/3:ℝ))| ≤ B+a^(-4/3:ℝ)*C := by
  have ha' := zero_lt_one.trans_le ha
  have he : a^(-4/3:ℝ)*a^(4/3:ℝ) = 1 := by rw [←Real.rpow_add ha']; norm_num
  have h₀ : v^(4/3:ℝ)*(x-y)-D*(1-a^(-4/3:ℝ)) =
      (v^(4/3:ℝ)*x-D)-a^(-4/3:ℝ)*((a*v)^(4/3:ℝ)*y-D) := by
    rw [Real.mul_rpow ha'.le hv.le,mul_sub (a^(-4/3:ℝ)),←mul_assoc,←mul_assoc,he]
    ring
  rw [h₀]
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ a^(-4/3:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

lemma scale_error (hη : 0 < η) (ha : 1 ≤ a) (hv : 0 < v) (k : ℝ) :
    (a*v)^η + (|k|/(a*v)^(2/3:ℝ))^η ≤ a^η*(v^η+(|k|/v^(2/3:ℝ))^η) := by
  have ha' := zero_lt_one.trans_le ha
  rw [Real.mul_rpow ha'.le hv.le, mul_add]
  refine add_le_add le_rfl (le_trans ?_ (le_mul_of_one_le_left
    (by positivity : 0 ≤ (|k|/v^(2/3:ℝ))^η) (Real.one_le_rpow ha hη.le)))
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (abs_nonneg k) (by positivity)
      (Real.rpow_le_rpow hv.le (le_mul_of_one_le_left hv.le ha) (by norm_num))) hη.le

/-- The mass of a frequency band follows from the tails at its two ends. Here `D` is the coefficient of
the tail and `x` is the square of the momentum factor. -/
lemma band_of_tail {μ : Measure ℝ} [IsFiniteMeasure μ] {x D k : ℝ} (hη : 0 < η) (ha : 1 < a)
    (h : ∀ v : ℝ, 0 < v → |v^(4/3:ℝ)*tail μ v - x*D| ≤ C*x*(v^η + (|k|/v^(2/3:ℝ))^η))
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hv : 0 < v) :
    |v^(4/3:ℝ)*μ.real {w | v < |w| ∧ |w| ≤ a*v} - x*(D*(1-a^(-4/3:ℝ)))| ≤
      (C*(1+a^(-4/3:ℝ)*a^η))*x*(v^η + (|k|/v^(2/3:ℝ))^η) := by
  have ha' := zero_lt_one.trans ha
  have hb := scaled_band_error ha.le hv (h v hv) (h (a*v) (by positivity))
  rw [band_eq _ ha.le hv,← mul_assoc]
  refine hb.trans (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (scale_error hη ha.le hv k) (by positivity)) (by positivity))) ?_)
  exact le_of_eq (by ring)

end Frequency

open Frequency

/-- The leading band coefficient is explicit for every fixed ratio a>1. -/
theorem StrongLimit.frequency_band (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11)
    {a : ℝ} (ha : 1 < a) :
    let D := 3*coefficient G/2*(1-a^(-4/3:ℝ))
    0 < D ∧ ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v →
      |v^(4/3:ℝ)*(Sk q k).real {w | v < |w| ∧ |w| ≤ a*v} - Dk k^2*D| ≤
        C*Dk k^2 * (v^η + (|k| / v^(2/3:ℝ))^η) := by
  intro D
  obtain ⟨C,η,hC,hη,he⟩ := h.frequency_tail hd hH h0 ht hm
  have ha' := zero_lt_one.trans ha
  have h₀ := coefficient_pos (h.zero_pos hd hH h0 ht)
  have h₁ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg ha (by norm_num : (-4/3:ℝ) < 0))
  refine ⟨by unfold D; positivity,C*(1+a^(-4/3:ℝ)*a^η),η,by positivity,hη,fun k v hv => ?_⟩
  have := (swapBond d).Sk_prob hH h0 ht k
  exact band_of_tail hη ha (fun v hv => by rw [← mul_div_assoc]; exact he k v hv) (sq_nonneg _)
    hC.le hv

end Kpz.Profile
