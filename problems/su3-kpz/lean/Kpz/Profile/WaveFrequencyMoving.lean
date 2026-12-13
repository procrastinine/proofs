import Kpz.Profile.WaveFrequencyLimit
import Kpz.Profile.WaveFrequencyBounds

/-!
# The frequency tail at nonzero momentum

When the cutoff exceeds the critical frequency scale, a current
interval asymptotic gives a tail estimate directly in the original
charge measure. The error is uniform in both momentum and cutoff,
including at frequencies tending to zero with momentum.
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

variable {A C B η : ℝ}

lemma intervalEstimate.all_radius (h : intervalEstimate q A C η) (hC : 0 < C) (hη : 0 < η)
    (hu : CurrentUpper q B) (hB : 0 < B) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1/3 ∧
      ∀ k v : ℝ, 0 < v → |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - A| ≤
        M * (v^δ + (|k| / v^(2/3:ℝ))^δ) := by
  let δ := min η (1/3:ℝ)
  have hδ : 0 < δ := lt_min hη (by norm_num)
  have hδ' : δ ≤ η := min_le_left _ _
  refine ⟨C+B+|A|,δ,by positivity,hδ,min_le_right _ _,?_⟩
  intro k v hv
  let r := |k| / v^(2/3:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  by_cases hs : v ≤ 1 ∧ r ≤ 1
  · refine (h k v hv hs.1 ((div_le_one (by positivity : 0 < v^(2/3:ℝ))).mp hs.2)).trans ?_
    exact mul_le_mul (by linarith [abs_nonneg A])
      (add_le_add (Real.rpow_le_rpow_of_exponent_ge hv hs.1 hδ')
        (Real.rpow_le_rpow_of_exponent_ge' hr hs.2 hδ.le hδ')) (by positivity) (by positivity)
  have ht : 1 ≤ v^δ + r^δ := by
    by_cases h₀ : v ≤ 1
    · have h₁ : 1 ≤ r := le_of_not_ge fun h₁ => hs ⟨h₀,h₁⟩
      exact (Real.one_le_rpow h₁ hδ.le).trans (le_add_of_nonneg_left (by positivity))
    exact (Real.one_le_rpow (le_of_not_ge h₀) hδ.le).trans
      (le_add_of_nonneg_right (by positivity))
  have h₀ := hu.rescaled k hv
  rw [rescaled_interval hv,one_mul] at h₀
  refine (abs_sub _ _).trans (le_trans ?_ (le_mul_of_one_le_right
    (by positivity : 0 ≤ C+B+|A|) ht))
  rw [abs_of_nonneg (by positivity : 0 ≤ v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v))]
  exact add_le_add_left (h₀.trans (le_add_of_nonneg_left hC.le)) _

lemma moving_bound (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hC : 0 < C) (hη : 0 < η) (hη' : η ≤ 1/3)
    (h : ∀ k v : ℝ, 0 < v → |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - A| ≤
        C * (v^η + (|k| / v^(2/3:ℝ))^η)) (k R : ℝ) (hR : 0 < R) :
    |R^(4/3:ℝ)*tail (Sk q k) R - Dk k^2*A/2| ≤
      3*C*Dk k^2 * (R^η + (|k| / R^(2/3:ℝ))^η) := by
  have := (swapBond d).Sk_prob hH h0 ht k
  let x := (|k| / R^(2/3:ℝ))^η / R^η
  have hx : 0 ≤ x := by unfold x; positivity
  let B := Dk k^2*C*(1+x)
  have hb : 0 ≤ B := by unfold B; positivity
  have he : x*R^η = (|k| / R^(2/3:ℝ))^η := div_mul_cancel₀ _ (by positivity)
  refine le_trans (tail_growth (A := Dk k^2*A) hR hη' hb ?_) ?_
  swap
  · unfold B
    rw [← he]
    exact le_of_eq (by ring)
  intro r hr
  have hr' := hR.trans_le hr
  have hv : (|k|/r^(2/3:ℝ))^η ≤ x * r^η := by
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ |k| / r^(2/3:ℝ))
      (div_le_div_of_nonneg_left (abs_nonneg k) (by positivity)
        (Real.rpow_le_rpow hR.le hr (by norm_num))) hη.le).trans ?_
    rw [← he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hr hη.le) hx
  have hp : r^(2/3:ℝ)*r^(-2/3:ℝ) = 1 := by rw [←Real.rpow_add hr']; norm_num
  have hw : second (Sk q k) r = Dk k^2*(Ik q k).real (Icc (-r) r) :=
    Kpz.setIntegral_sq_of_ward (Sk_ward hH h0 ht k) _ measurableSet_Icc
  rw [hw, show Dk k^2*(Ik q k).real (Icc (-r) r) - r^(2/3:ℝ)*(Dk k^2*A) =
    Dk k^2*r^(2/3:ℝ) * (r^(-2/3:ℝ)*(Ik q k).real (Icc (-r) r) - A) by
      rw [mul_sub,mul_assoc (Dk k^2) (r^(2/3:ℝ)) _,← mul_assoc (r^(2/3:ℝ)) (r^(-2/3:ℝ)),hp]; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ Dk k^2*r^(2/3:ℝ))]
  refine (mul_le_mul_of_nonneg_left ((h k r hr').trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hv _) hC.le)) (by positivity : 0 ≤ Dk k^2*r^(2/3:ℝ))).trans_eq ?_
  rw [Real.rpow_add hr' (2/3) η]
  unfold B
  ring

end Frequency

/-- The unscaled tail has the same coefficient as the limiting
frequency law whenever v tends to zero and |k|/v^(2/3) tends to zero. -/
theorem StrongLimit.frequency_tail (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v →
      |v^(4/3:ℝ)*Frequency.tail (Sk q k) v - Dk k^2*(3*coefficient G)/2| ≤
        C*Dk k^2 * (v^η + (|k| / v^(2/3:ℝ))^η) := by
  obtain ⟨C,η,hC,hη,hi⟩ := h.optical_interval hd hH h0 ht hm
  obtain ⟨B,hB,hb⟩ := h.current_upper hd hH h0 ht
  obtain ⟨M,δ,hM,hδ,hδ',he⟩ := Frequency.intervalEstimate.all_radius
    (A := 3*coefficient G) hi hC hη hb hB
  exact ⟨3*M,δ,by positivity,hδ,Frequency.moving_bound hH h0 ht hM hδ hδ' he⟩

end Kpz.Profile
