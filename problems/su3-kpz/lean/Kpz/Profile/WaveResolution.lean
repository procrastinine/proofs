import Kpz.Profile.WaveBernstein
import Kpz.Profile.LimitUniform
import Kpz.Profile.WaveLimits
import Kpz.Transport.MomentumFiber

/-!
# Resolving the wavevector at zero

A trigonometric approximation to the charge response need not match the
normalization at zero exactly. Away from an extremely small central interval
one can divide by momentum squared. In the remaining interval the finite-time
comparison with the current at zero controls the true quotient, while the
polynomial estimate controls the approximation.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

open Kpz.Transport Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {N α C p : ℝ}

/-- Quantitative finite-span approximation before division by the lattice dispersion. -/
def TrigonometricApproximation (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/100 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
    ∃ (n : ℕ) (u : ℕ → ℝ), 0 < n ∧ (n:ℝ) ≤ N^(2+16*α) ∧
      (∀ k : ℝ, |cosinePolynomial n u k| ≤ 2) ∧
      (∀ p : ℝ, |p| ≤ N^(1/10:ℝ) →
        |chargeCos q (p / N^2) (N^3) - cosinePolynomial n u (p / N^2)| ≤
          C * Dk (p / N^2)^2 * N^(4-α/2) + C * N^(-100:ℝ))

/-- On a bounded momentum interval the current expansion gives a quantitative
modulus at zero at each physical scale. -/
theorem wave_modulus_zero (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 1 ≤ N) (hp : |p| ≤ 1) :
    |wave q N p - wave q N 0| ≤ 2 * p^2 * N^4 := by
  have hn := zero_lt_one.trans_le hN
  by_cases hp' : p = 0
  · simp [hp']
  have hz : |p| ≤ π * N^2 := hp.trans (one_le_mul_of_one_le_of_one_le
    (by linarith [pi_gt_three]) (one_le_pow₀ hN))
  have hk := (zone_iff hn).2 hz
  let k := p / N^2
  have hD : 0 < Dk k := (mul_pos (div_pos (by norm_num) pi_pos)
    (abs_pos.mpr (div_ne_zero hp' (pow_ne_zero 2 hn.ne')))).trans_le (Dk_ge_abs_jordan hk)
  have he : |departure q k (N^3) - Dk k^2/2 * clockMoment q (N^3)| ≤
      Dk k^4 * ((2/3)*(N^3)^3 + (4/3)*(N^3)^4) :=
    physical_single_clock_error hd hH h0 htr k _ (by positivity)
  have hx : (2/3)*(N^3)^3 + (4/3)*(N^3)^4 ≤ 2 * (N^3)^4 := by
    linarith only [pow_le_pow_right₀ (one_le_pow₀ hN (n := 3)) (show 3 ≤ 4 by decide)]
  rw [wave_eq_div hd hH h0 htr hn hp' hz, wave_zero hd hH h0 htr hn]
  change |departure q k (N^3) / (N^4 * Dk k^2) - _| ≤ _
  rw [show departure q k (N^3) / (N^4 * Dk k^2) - clockMoment q (N^3) / (2*N^4) =
    (departure q k (N^3) - Dk k^2/2 * clockMoment q (N^3)) / (N^4 * Dk k^2)
      by field_simp, abs_div, abs_of_pos (by positivity : 0 < N^4 * Dk k^2)]
  calc _ ≤ Dk k^4 * (2 * (N^3)^4) / (N^4 * Dk k^2) :=
       div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hx (by positivity))) (by positivity)
    _ = 2 * Dk k^2 * N^8 := by field_simp
    _ ≤ 2 * k^2 * N^8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Kpz.Dk_sq_le k) (by norm_num)) (by positivity)
    _ = _ := by unfold k; field_simp

private lemma scaled_quotient {n : ℕ} {u : ℕ → ℝ}
    (hn : 0 < n) (hN : 0 < N) (hnN : (n:ℝ) ≤ N^(2+16*α))
    (hb : ∀ k : ℝ, |cosinePolynomial n u k| ≤ 2) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      (∀ p : ℝ, p^2 * g p = cosinePolynomial n u 0 - cosinePolynomial n u (p/N^2)) ∧
      (∀ p : ℝ, |deriv g p| ≤ 12 * N^(48*α)) := by
  obtain ⟨f, hf, he, hu⟩ := cosine_quotient_derivative hn hb
  let g := fun p => f (p / N^2) / N^4
  have hd (p : ℝ) : HasDerivAt g (deriv f (p/N^2) * (1 / N^2) / N^4) p :=
    ((hf _).hasDerivAt.comp p ((hasDerivAt_id' p).div_const (N^2))).div_const (N^4)
  refine ⟨g, fun p => (hd p).differentiableAt, ?_, ?_⟩
  · intro p
    rw [← he]
    unfold g
    field_simp
  · intro p
    have hb' := (hu (p / N^2)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) hnN 3) (by norm_num))
    have hpow : (N^(2+16*α))^3 = N^6 * N^(48*α) := by
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_natCast N 6, ← Real.rpow_add hN]
      congr 1
      push_cast
      ring
    rw [hpow] at hb'
    rw [(hd p).deriv, abs_div, abs_mul, abs_of_pos (by positivity : 0 < N^4),
      abs_of_pos (by positivity : 0 < 1/N^2)]
    calc _ ≤ 12 * (N^6 * N^(48*α)) * (1/N^2) / N^4 := by gcongr
      _ = _ := by field_simp

private lemma division_cost (hN : 1 ≤ N) (hα : α < 1/100) (hp : N^(-18:ℝ) ≤ |p|) :
    N^(-100:ℝ) ≤ p^2 * N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  have hh := pow_le_pow_left₀ (by positivity) hp 2
  rw [← Real.rpow_mul_natCast hn.le, sq_abs] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hn.le (-(α/2))))
  rw [← Real.rpow_add hn]
  apply Real.rpow_le_rpow_of_exponent_le hN
  push_cast
  linarith

private lemma scale_dispersion (hN : 0 < N) (p α : ℝ) :
    Dk (p/N^2)^2 * N^(4-α/2) ≤ p^2 * N^(-(α/2)) := by
  have he : N^(4-α/2) = N^4 * N^(-(α/2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_ofNat]
  rw [he]
  exact (mul_le_mul_of_nonneg_right (Kpz.Dk_sq_le _) (by positivity)).trans_eq (by field_simp)

private lemma away_bound (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {Y g : ℝ → ℝ} (hN : 1 ≤ N) (hα : α < 1/100) (hC : 0 < C)
    (he : ∀ p : ℝ, p^2 * g p = Y 0 - Y (p/N^2))
    (hu : ∀ p : ℝ, |p| ≤ N^(1/10:ℝ) →
      |chargeCos q (p / N^2) (N^3) - Y (p / N^2)| ≤
        C * Dk (p / N^2)^2 * N^(4-α/2) + C * N^(-100:ℝ))
    (hp : N^(-18:ℝ) ≤ |p|) (hp' : |p| ≤ N^(1/10:ℝ)) :
    |wave q N p - g p| ≤ (8 + 3*C) * N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  have hpp := sq_pos_of_ne_zero (abs_pos.mp ((Real.rpow_pos_of_pos hn _).trans_le hp))
  have hq : chargeCos q 0 (N^3) = 1 := by
    have hh := departure_currentWave hd hH h0 htr hn 0
    rw [zero_div] at hh
    change 1 - chargeCos q 0 (N^3) = _ at hh
    simp [Dk] at hh
    linarith
  have hy := hu 0 (by rw [abs_zero]; positivity)
  rw [zero_div, hq, show Dk 0 = 0 by simp [Dk], zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, zero_add] at hy
  have hz := hu p hp'
  have hu' := mul_le_mul_of_nonneg_left (scale_dispersion hn p α) hC.le
  have hv := mul_le_mul_of_nonneg_left (division_cost hN hα hp) hC.le
  have hD := wave_discrepancy hd hH h0 htr hn p
  have h₄ : 8 / N^4 ≤ 8 * N^(-(α/2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast N 4, ← Real.rpow_neg hn.le]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hN
    push_cast
    linarith
  change |1 - chargeCos q _ _ - _| ≤ _ at hD
  apply (mul_le_mul_iff_right₀ hpp).mp
  rw [← abs_of_nonneg (sq_nonneg p), ← abs_mul, mul_sub, he, abs_of_nonneg (sq_nonneg p)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hy, abs_le.mp hz, hu', hv, abs_le.mp hD,
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg p)]

private lemma central_modulus (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 1 ≤ N) (hα : α < 1/100) (hp : |p| ≤ N^(-18:ℝ)) :
    |wave q N p - wave q N 0| ≤ 2 * N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  have h₁ : |p| ≤ 1 := hp.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at h₂
  apply (wave_modulus_zero hd hH h0 htr hN h₁).trans
  calc _ ≤ 2 * (N^(-18:ℝ))^2 * N^4 := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_natCast N 4, ← Real.rpow_add hn]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le hN
      push_cast
      linarith

private lemma central_slope {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hu : ∀ p : ℝ, |deriv g p| ≤ 12 * N^(48*α))
    (hN : 1 ≤ N) (hα : α < 1/100) (hp : |p| ≤ N^(-18:ℝ)) :
    |g (N^(-18:ℝ)) - g p| ≤ 24 * N^(-(α/2)) := by
  have hn := zero_lt_one.trans_le hN
  have hs : |N^(-18:ℝ) - p| ≤ 2 * N^(-18:ℝ) := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (Real.rpow_pos_of_pos hn _)]
    linarith
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg x) (fun x _ => by simpa only [Real.norm_eq_abs] using hu x)
    (mem_univ p) (mem_univ (N^(-18:ℝ)))
  simp only [Real.norm_eq_abs] at h
  apply h.trans
  calc _ ≤ 12 * N^(48*α) * (2 * N^(-18:ℝ)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 24 * N^(48*α + (-18:ℝ)) := by rw [Real.rpow_add hn]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (by norm_num)

/-- A trigonometric approximation gives a differentiable approximation to
the quotient, including at zero. The estimate also holds outside the
central interval by the quadratic tails of the two quotients. -/
theorem resolved_quotient (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (hN : 1 ≤ N) (ha' : α < 1/100) (hC : 0 < C) {n : ℕ} {u : ℕ → ℝ}
    (hn : 0 < n) (hnN : (n:ℝ) ≤ N^(2+16*α)) (hb : ∀ k, |cosinePolynomial n u k| ≤ 2)
    (hu : ∀ p : ℝ, |p| ≤ N^(1/10:ℝ) →
      |chargeCos q (p / N^2) (N^3) - cosinePolynomial n u (p / N^2)| ≤
        C * Dk (p / N^2)^2 * N^(4-α/2) + C * N^(-100:ℝ)) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      (∀ p, p^2 * g p = cosinePolynomial n u 0 - cosinePolynomial n u (p/N^2)) ∧
      (∀ p, |wave q N p - g p| ≤ (36+3*C)*N^(-(α/2))) ∧
      (∀ p, |deriv g p| ≤ 12*N^(48*α)) := by
  have hNp := zero_lt_one.trans_le hN
  obtain ⟨g, hg, he, hdg⟩ := scaled_quotient hn hNp hnN hb
  refine ⟨g,hg,he,?_,hdg⟩
  intro p
  by_cases hp : |p| ≤ N^(1/10:ℝ)
  case neg =>
    have htail : p^2 * |wave q N p-g p| ≤ 12 := by
      have hv := abs_sub (wave q N p) (g p)
      rw [abs_of_nonneg (wave_nonneg q N p)] at hv
      have ht : p^2 * |g p| ≤ 4 := by
        rw [← abs_of_nonneg (sq_nonneg p), ← abs_mul, he]
        exact (abs_sub _ _).trans (by linarith only [hb 0,hb (p/N^2)])
      linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg p),ht,
        wave_tail hd hH h0 htr hNp p]
    have hsq := pow_le_pow_left₀ (by positivity) (not_le.mp hp).le 2
    rw [sq_abs, ← Real.rpow_mul_natCast hNp.le] at hsq
    have ht := (mul_le_mul_of_nonneg_right hsq (abs_nonneg (wave q N p-g p))).trans htail
    rw [mul_comm, ← le_div_iff₀ (by positivity), div_eq_mul_inv, ← Real.rpow_neg hNp.le] at ht
    refine ht.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hN
      (by push_cast; linarith)) (by positivity) (by positivity))
  have haway (y : ℝ) := away_bound (p := y) (Y := cosinePolynomial n u) hd hH h0 htr hN ha' hC he hu
  by_cases hh : N^(-18:ℝ) ≤ |p|
  · exact (haway p hh hp).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  let r := N^(-18:ℝ)
  have hrp : 0 < r := Real.rpow_pos_of_pos hNp _
  have hpr : |p| ≤ r := (not_le.mp hh).le
  have hrr : |r| = N^(-18:ℝ) := abs_of_pos hrp
  have hr' : |r| ≤ N^(1/10:ℝ) := hrr.le.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h₁ := central_modulus hd hH h0 htr hN ha' hpr
  have h₂ := central_modulus hd hH h0 htr hN ha' hrr.le
  have h₃ := haway r hrr.ge hr'
  have h₄ := central_slope hg hdg hN ha' hpr
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃, abs_le.mp h₄]

theorem TrigonometricApproximation.resolution (h : TrigonometricApproximation q)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    Resolution (wave q) := by
  intro α ha ha'
  obtain ⟨C,hC,hr⟩ := h α ha ha'
  refine ⟨36+3*C, by positivity, ?_⟩
  filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with N hrN hN
  obtain ⟨n,u,hn,hnN,hb,hu⟩ := hrN
  obtain ⟨g,hg,_,he,hdg⟩ := resolved_quotient hd hH h0 htr hN ha' hC hn hnN hb hu
  exact ⟨g,hg,fun p _ => he p,fun p => (hdg p).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end Kpz.Profile
