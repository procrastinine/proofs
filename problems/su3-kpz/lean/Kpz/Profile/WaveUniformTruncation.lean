module

public import Kpz.Profile.WaveUniformStable

/-!
# Absolute Fourier bounds for the comparison of two covariance kernels

The low frequencies are estimated by the energy on the two circles.
An exponential decay estimate for individual coefficients bounds the
remaining frequencies. The cutoff is chosen in terms of a small power
of the dimension, so no logarithmic lower threshold is required.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {d N T : ℝ}

namespace Fourier

private def weight (ρ : ℝ) (j : ℤ) := Real.exp (-(ρ * |(j:ℝ)|))

private lemma geometric {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 + 2/ρ ∧ HasSum (weight ρ) w := by
  have hj : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hρ])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-ρ)).le hj
  have hp := sub_pos.mpr hj
  have hb : Real.exp (-ρ) * (1 - Real.exp (-ρ))⁻¹ ≤ 1/ρ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp hρ]
    have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ρ) (Real.exp_pos (-ρ)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hi
    linarith only [hi]
  refine ⟨(1-Real.exp (-ρ))⁻¹ + Real.exp (-ρ) * (1-Real.exp (-ρ))⁻¹,
    by positivity,?_,HasSum.of_nat_of_neg_add_one ?_ ?_⟩
  · have he : (1-Real.exp (-ρ))⁻¹ = 1 + Real.exp (-ρ)*(1-Real.exp (-ρ))⁻¹ := by
      field_simp
      ring
    rw [div_eq_mul_inv] at hb ⊢
    linarith only [he,hb]
  · refine hg.congr_fun ?_
    intro i
    rw [weight,Int.cast_natCast,abs_of_nonneg (by positivity : (0:ℝ) ≤ i),
      ← Real.exp_nat_mul]
    congr 1
    ring
  · refine (hg.mul_left (Real.exp (-ρ))).congr_fun ?_
    intro i
    rw [weight,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1),← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring

private lemma geometric_pair (hN : 16 ≤ N) :
    ∃ w, 0 ≤ w ∧ w ≤ N^2 ∧ HasSum
      (fun i : ℤ × ℤ => Real.exp (-(1024/N * (|(i.1:ℝ)| + |(i.2:ℝ)|)))) w := by
  have hn : 0 < N := by linarith only [hN]
  obtain ⟨w,hw,hu,hs⟩ := geometric (by positivity : 0 < 1024/N)
  have hi : w ≤ N := by
    rw [div_div_eq_mul_div] at hu
    linarith only [hu,hN]
  have hz : 0 ≤ weight (1024/N) := fun _ => (Real.exp_pos _).le
  refine ⟨w*w,mul_nonneg hw hw,by rw [sq]; exact mul_self_le_mul_self hw hi,?_⟩
  refine (hs.mul hs (hs.summable.mul_of_nonneg hs.summable hz hz)).congr_fun ?_
  intro i
  rw [weight,weight,← Real.exp_add,mul_add,neg_add]

private def box (X : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌊X⌋) ⌊X⌋ ×ˢ Finset.Icc (-⌊X⌋) ⌊X⌋

private lemma box_mem {X : ℝ} {i : ℤ × ℤ} :
    i ∈ box X ↔ |(i.1:ℝ)| ≤ X ∧ |(i.2:ℝ)| ≤ X := by
  have he (j : ℤ) : j ∈ Finset.Icc (-⌊X⌋) ⌊X⌋ ↔ |(j:ℝ)| ≤ X := by
    rw [Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,abs_le,neg_le]
  rw [box,Finset.mem_product,he,he]

private lemma box_card {X : ℝ} (hx : 1 ≤ X) :
    ((box X).card : ℝ) ≤ (4*X)^2 := by
  have hz : (0:ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr (zero_le_one.trans hx)
  have he : (⌊X⌋+1 - -⌊X⌋).toNat = 2*⌊X⌋.toNat+1 := by omega
  rw [box,Finset.card_product,Int.card_Icc,he,Nat.cast_mul,← sq]
  apply pow_le_pow_left₀ (by positivity)
  have hf : (⌊X⌋.toNat : ℝ) ≤ X := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hz]
    exact Int.floor_le _
  push_cast
  linarith only [hf,hx]

private lemma box_sum {X Y : ℝ} (hx : 1 ≤ X) (hy : 0 ≤ Y)
    (c : ℤ × ℤ → ℂ) (hc : ∑ i ∈ box X, ‖c i‖^2 ≤ Y^2) :
    ∃ w, w ≤ 4*X*Y ∧ HasSum (fun i => if i ∈ box X then ‖c i‖ else 0) w := by
  have hx' := zero_lt_one.trans_le hx
  refine ⟨∑ i ∈ box X, ‖c i‖, ?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    have ha := Finset.sum_mul_sq_le_sq_mul_sq (box X) (fun _ => (1:ℝ)) (fun i => ‖c i‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at ha
    rw [mul_pow (4*X) Y]
    exact ha.trans (mul_le_mul (box_card hx) hc (by positivity) (by positivity))
  · have hb : HasSum (fun i => if i ∈ box X then ‖c i‖ else 0)
        (∑ i ∈ box X, if i ∈ box X then ‖c i‖ else 0) :=
      hasSum_sum_of_ne_finset_zero (fun _ hi => ite_eq_right hi)
    rwa [Finset.sum_congr rfl (fun i hi => ite_eq_left hi)] at hb

private lemma tail_exp (hd : 1 ≤ d) (hN : 0 < N) {s : ℝ}
    (hs : N*d^(1/100:ℝ)/4 < s) :
    Real.exp (-(2048/N * s)) ≤ d^(-(2:ℝ)) * Real.exp (-(1024/N * s)) := by
  have hd₀ := zero_lt_one.trans_le hd
  rw [Real.rpow_def_of_pos hd₀,← Real.exp_add,Real.exp_le_exp]
  have hj : log d ≤ 100*d^(1/100:ℝ) := by
    rw [Real.rpow_def_of_pos hd₀]
    linarith only [Real.add_one_le_exp (log d*(1/100))]
  have hi : 256*d^(1/100:ℝ) ≤ 1024/N*s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hN]
    linarith only [hs]
  rw [show 2048/N = 2*(1024/N) by ring]
  linarith only [hj,hi,Real.log_nonneg hd]

private lemma total (hd : 1 ≤ d) (hN : 16 ≤ N) :
    4 * (N*d^(1/100:ℝ)/4) * (N^34/d^2) + 2*N^7*d^(-(2:ℝ))*N^2 ≤
    N^36*d^(-(199/100:ℝ)) := by
  have hd₀ := zero_lt_one.trans_le hd
  have hn : 1 ≤ N := by linarith only [hN]
  have h₀ : 4 * (N*d^(1/100:ℝ)/4) * (N^34/d^2) =
      N^35*d^(-(199/100:ℝ)) := by
    rw [show -(199/100:ℝ) = 1/100 + -2 by norm_num,Real.rpow_add hd₀,
      Real.rpow_neg hd₀.le,Real.rpow_two]
    ring
  rw [h₀]
  have hk : N^9 ≤ N^35 := pow_le_pow_right₀ hn (by decide)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hd (by norm_num : -(2:ℝ) ≤ -(199/100:ℝ))
  have h₂ : 2*N^7*d^(-(2:ℝ))*N^2 ≤ 2*N^35*d^(-(199/100:ℝ)) := by
    rw [show 2*N^7*d^(-(2:ℝ))*N^2 = 2*N^9*d^(-(2:ℝ)) by ring]
    exact mul_le_mul (by linarith only [hk]) h₁ (by positivity) (by positivity)
  have h₃ : 3*N^35*d^(-(199/100:ℝ)) ≤ N^36*d^(-(199/100:ℝ)) := by
    rw [show N^36 = N*N^35 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)) (by positivity)
  linarith only [h₂,h₃]

/-- Control on both unit circles, with an arbitrarily phased sum
`f` of the coefficients. -/
theorem bound (hd : 1 ≤ d) (hN : 16 ≤ N) {f : ℤ × ℤ → ℂ} {v : ℂ}
    (hs : HasSum f v) (h₂ : ∀ s : Finset (ℤ × ℤ), ∑ i ∈ s, ‖f i‖^2 ≤ (N^34/d^2)^2)
    (h₁ : ∀ i, ‖f i‖ ≤ 2*N^7 * Real.exp (-(2048/N * (|(i.1:ℝ)| + |(i.2:ℝ)|)))) :
    ‖v‖ ≤ N^36 * d^(-(199/100:ℝ)) := by
  have hd₀ := zero_lt_one.trans_le hd
  have hn : 0 < N := by linarith only [hN]
  let X := N*d^(1/100:ℝ)/4
  have hx : 1 ≤ X := by
    have hp := mul_le_mul hN (Real.one_le_rpow hd (by norm_num : (0:ℝ) ≤ 1/100))
      (by norm_num) hn.le
    unfold X
    linarith only [hp]
  obtain ⟨l,hl,hs₁⟩ := box_sum hx (by positivity) f (h₂ _)
  obtain ⟨g,hg,hg',hs₂⟩ := geometric_pair hN
  refine (hs.norm_le_of_bounded (hs₁.add (hs₂.mul_left (2*N^7*d^(-(2:ℝ))))) ?_).trans
    ((add_le_add hl (mul_le_mul_of_nonneg_left hg' (by positivity))).trans (total hd hN))
  intro i
  split_ifs with hi
  · exact le_add_of_nonneg_right (by positivity)
  · rw [zero_add,mul_assoc (2*N^7)]
    refine (h₁ i).trans (mul_le_mul_of_nonneg_left (tail_exp hd hn ?_) (by positivity))
    rw [box_mem] at hi
    unfold X at hi
    by_contra! he
    exact hi ⟨by linarith only [he,abs_nonneg (i.2:ℝ)],by linarith only [he,abs_nonneg (i.1:ℝ)]⟩

theorem summable (hN : 16 ≤ N) {f : ℤ × ℤ → ℂ}
    (h₁ : ∀ i, ‖f i‖ ≤ 2*N^7 * Real.exp (-(2048/N * (|(i.1:ℝ)| + |(i.2:ℝ)|)))) :
    Summable f := by
  have hn : 0 < N := by linarith only [hN]
  obtain ⟨g,_,_,hs⟩ := geometric_pair hN
  refine Summable.of_norm_bounded (hs.mul_left (2*N^7)).summable ?_
  intro i
  refine (h₁ i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) hn.le) (by positivity))

end Fourier

end Kpz.Profile.UniformColour.Certificate
