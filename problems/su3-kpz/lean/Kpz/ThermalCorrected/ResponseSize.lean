import Kpz.ThermalCorrected.FiniteErasure

/-!
# Choosing the spin size for an approximate response

A slight increase in the spin relative to the inverse cube root of
frequency absorbs both the high-frequency tail and the cost of
summing over time scales. The duration stays below the cube of the
chosen spin size, so polynomial lengths suffice.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

open timeSum
variable {X : Spectrum}

namespace FiniteResponse

private lemma small_power (C : ℝ) {p A : ℝ} (hp : 0 < p) (ha : 0 < A) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, C*w^p ≤ A := by
  have h : Tendsto (fun w : ℝ => C*w^p) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuous_rpow_const hp.le).continuousAt (x:=(0:ℝ))
    simpa [Real.zero_rpow hp.ne'] using
      (h₁.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
  exact h.eventually (ge_mem_nhds ha)

theorem sizes {η a A B C D E : ℝ} (he : 0 < η) (he' : η ≤ 1/6)
    (hea : a = 1/3-η/12) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (s₀ : ℕ) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ (s : ℕ) (T : ℝ),
      s₀ ≤ s ∧ 1 ≤ s ∧ 1 ≤ T ∧ T ≤ (s:ℝ)^3 ∧
      (s:ℝ)^2 * w^(2*(1/3+η)) ≤ 4 ∧
      E*T^(1-2*a) ≤ A/4 * s ∧
      (C*w^(a-1)+D)*B*s ≤ A/4*T := by
  let b := 1/3+η
  let c := 1+2*η
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have h₁ : 0 < b-c*(1-2*a) := by unfold b c; rw [hea]; nlinarith
  have h₂ : 0 < a-1-b+c := by unfold b c; linarith
  have h₃ : Tendsto (fun w : ℝ => w^(-b)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hb)
  filter_upwards [h₃.eventually (eventually_ge_atTop (s₀:ℝ)),
    small_power E h₁ (by positivity : 0 < A/4),
    small_power (2*(C+D)*B) h₂ (by positivity : 0 < A/4),
    self_mem_nhdsWithin,eventually_le_nhds (show (0:ℝ)<1 by norm_num)
      |>.filter_mono nhdsWithin_le_nhds] with w hd hu hv hw hw₁
  have hw₀ : 0 < w := hw
  let s := ⌈w^(-b)⌉₊
  have hs : w^(-b) ≤ (s:ℝ) := Nat.le_ceil _
  have hl : 1 ≤ w^(-b) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₀ hw₁ (by linarith)
  have hs' : (s:ℝ) ≤ 2*w^(-b) := by
    have hh : (s:ℝ) < w^(-b)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨s,w^(-c),by exact_mod_cast hd.trans hs,by exact_mod_cast hl.trans hs,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₀ hw₁ (by linarith),?_,?_,?_,?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 3)
    rw [← Real.rpow_natCast (w^(-b)),← Real.rpow_mul hw₀.le]
    apply Real.rpow_le_rpow_of_exponent_ge hw₀ hw₁
    unfold b c
    push_cast
    linarith
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs' 2)
      (show 0 ≤ w^(2*b) by positivity)).trans_eq ?_
    rw [mul_pow,mul_assoc,← Real.rpow_two (w^(-b)),← Real.rpow_mul hw₀.le,
      ← Real.rpow_add hw₀,show -b*2+2*b=0 by ring,Real.rpow_zero]
    norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A/4))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ w^(-b)))
    rw [← Real.rpow_mul hw₀.le,mul_assoc,← Real.rpow_add hw₀,
      show b-c*(1-2*a)+ -b= -c*(1-2*a) by ring]
  · have h : 1 ≤ w^(a-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw₀ hw₁ (by linarith)
    calc
      _ ≤ ((C+D)*w^(a-1))*B*(2*w^(-b)) := by
        gcongr
        rw [add_mul]
        gcongr
        exact le_mul_of_one_le_right hD.le h
      _ = 2*(C+D)*B*w^(a-1-b+c)*w^(-c) := by
        rw [mul_assoc (2*(C+D)*B),← Real.rpow_add hw₀,
          show a-1-b+c+ -c = a-1+ -b by ring,Real.rpow_add hw₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)

theorem positive_mass {s T A B m u r p : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hA : 0 < A) (hB : 0 < B) (hp : 0 ≤ p)
    (hu : u*B*s ≤ A/4*T) (hr : r ≤ A/4*s) (hsize : s^2*p ≤ 4)
    (h : A*s ≤ (T*m+u)*(B*s^2)/T + r) : (A/(2*B))^2/4*p ≤ m^2 := by
  have hh : (A*s-r)*T ≤ (T*m+u)*(B*s^2) :=
    (le_div_iff₀ hT).mp (by linarith)
  have hm : A/(2*B) ≤ m*s := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (mul_pos hs hT)
    linarith [mul_le_mul_of_nonneg_right hu hs.le,mul_le_mul_of_nonneg_right hr hT.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) hp).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hsize (sq_nonneg m)

end FiniteResponse
end Kpz.ThermalTransport
