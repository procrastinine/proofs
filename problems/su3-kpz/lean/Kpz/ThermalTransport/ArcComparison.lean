import Kpz.ThermalTransport.Arcs

/-!
# Stability of the current exponents

A fixed rescaling of momentum and an additive quadratic error in
frequency preserve the upper and lower estimates. Only the lower
estimate needs a comparison in a neighborhood of zero momentum.
-/

namespace Kpz.ThermalTransport

variable {X Y : ℝ → ℝ → ℝ} {a b C ε : ℝ}

theorem UpperArc.compare (h : UpperArc X) (ha : 0 < a) (hc : 0 ≤ C)
    (e : ∀ k w, Y k w ≤ a*X (b*k) w + C*w^2) : UpperArc Y := by
  intro δ hδ
  obtain ⟨M,r,hm,hr,h⟩ := h δ hδ
  refine ⟨a*M+C,min r 1,by positivity,by positivity,?_⟩
  intro k w hw hu
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  have he : w^2 ≤ w^((2:ℝ)/3-δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hw h₂ (by push_cast; linarith)
  refine (e k w).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ w hw h₁) ha.le)
    (mul_le_mul_of_nonneg_left he hc)

theorem LowerArc.compare (h : LowerArc X) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ C) (hε : 0 < ε) (e : ∀ k w, |k| ≤ ε → X (b*k) w ≤ a*Y k w + C*w^2) :
    LowerArc Y := by
  intro δ hδ
  let d := min δ (1/6)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨c,r,hc',hr,h⟩ := h d hd
  let c' := min ε (min (c/b) (c/(2*a)))
  have hp : 0 < c' := by unfold c'; positivity
  refine ⟨c',min r (min 1 (c/(2*(C+1)))),hp,by positivity,?_⟩
  intro k w hw hu hk
  obtain ⟨hw₁,hw₂,hw₃⟩ := (show w ≤ r ∧ w ≤ 1 ∧ w ≤ c/(2*(C+1)) by
    simpa only [le_min_iff] using hu)
  let t := (2:ℝ)/3+2*d
  have ht : t ≤ 1 := by unfold t d; linarith [min_le_right δ ((1:ℝ)/6)]
  have hw' : w ≤ w^t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hw₂ ht
  have hδ' : w^((2:ℝ)/3+2*δ) ≤ w^t :=
    Real.rpow_le_rpow_of_exponent_ge hw hw₂ (by unfold t d; linarith [min_le_left δ ((1:ℝ)/6)])
  have he : |k| ≤ ε := hk.trans ((mul_le_of_le_one_right hp.le
    (Real.rpow_le_one hw.le hw₂ (by positivity))).trans (min_le_left ..))
  have he' : b*c' ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp ((min_le_right ..).trans (min_le_left ..))
  have hh : |b*k| ≤ c*w^t := by
    rw [abs_mul,abs_of_pos hb]
    refine (mul_le_mul_of_nonneg_left hk hb.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul he' hδ' (by positivity) hc'.le
  have hh' := (h _ _ hw hw₁ hh).trans (e k w he)
  have hC : C*w^2 ≤ c/2 * w^t := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hw₃
    rw [sq,← mul_assoc]
    exact mul_le_mul (by nlinarith) hw' hw.le (by positivity)
  have hl : a*c' ≤ c/2 := by
    have hf : c' ≤ c/(2*a) := (min_le_right ..).trans (min_le_right ..)
    linarith [(le_div_iff₀ (by positivity : 0 < 2*a)).mp hf]
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  refine (mul_le_mul hl hδ' (by positivity) (by positivity)).trans ?_
  change c * w^t ≤ _ at hh'
  linarith

end Kpz.ThermalTransport
