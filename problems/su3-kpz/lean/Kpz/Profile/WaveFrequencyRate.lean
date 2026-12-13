import Kpz.Profile.WaveFrequencyLaw
import Kpz.Profile.WaveMoments
import Kpz.Transport.LogAverageKernel

/-!
# A rate for the characteristic function on the frequency scale

The power error for the charge response is quadratic in spatial
momentum. At short times the quadratic estimate from the Ward
identity extends this error to every positive scale. Dilation then
gives a rate for the rescaled characteristic function whose time
exponent can be taken arbitrarily close to four thirds.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

lemma response_coarse (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {A : ℝ} (hg : ∀ p, G p ≤ A) (hg' : ∀ p, 0 ≤ G p)
    {N : ℝ} (hN : 0 < N) (p : ℝ) :
    |chargeCos q (p/N^2) (N^3) - response G p| ≤ p^2*(N^2+A) := by
  obtain ⟨c,_,hc⟩ := exists_concrete_chain hd
  obtain ⟨X,_,_,hct⟩ := hc q hH h0 ht
  have h := Kpz.Transport.departure_quadratic X.toL (p/N^2) (N^3)
  change 1-Ckt X (p/N^2) (N^3) ≤ (2:ℝ)/2 * Dk (p/N^2)^2 * (N^3)^2 at h
  rw [show (2:ℝ)/2 = 1 by norm_num,one_mul] at h
  have h' : 1-Ckt X (p/N^2) (N^3) ≤ p^2*N^2 := by
    refine h.trans ((mul_le_mul_of_nonneg_right (Dk_sq_le _) (sq_nonneg _)).trans_eq ?_)
    field_simp
  have hh : chargeCos q (p/N^2) (N^3) = Ckt X (p/N^2) (N^3) :=
    by simp only [chargeCos,Ckt,hct]
  rw [hh,response,abs_le]
  have he := one_sub_Ckt_nonneg X (p/N^2) (N^3)
  have hl := mul_le_mul_of_nonneg_left (hg p) (sq_nonneg p)
  have hn := mul_nonneg (sq_nonneg p) (hg' p)
  constructor <;> linarith [mul_nonneg (sq_nonneg p) (sq_nonneg N)]

theorem StrongLimit.all_response_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ c →
      ∀ N : ℝ, 0 < N → ∀ p : ℝ,
        |chargeCos q (p/N^2) (N^3) - response G p| ≤ p^2*(C*N^(-δ)) := by
  obtain ⟨c,C,hc,hC,he⟩ := h.response_rate hd hH h0 ht
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨A,hA,hg⟩ := h.bounded hd hH h0 ht
  have h₀ : 1 ≤ N₀ := (hN₀ N₀ le_rfl).2
  have h₁ := zero_lt_one.trans_le h₀
  let B := (N₀^2+A)*N₀^c
  have hB : 0 ≤ B := by
    have : 0 < A := by linarith
    unfold B
    positivity
  refine ⟨c,C+B,hc,by positivity,?_⟩
  intro δ hδ hδ' N hN p
  rcases le_total N₀ N with hn|hn
  · exact ((hN₀ N hn).1 p).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_right hB)
        (Real.rpow_le_rpow_of_exponent_le (h₀.trans hn) (neg_le_neg hδ')) (by positivity)
        (by positivity)) (sq_nonneg _))
  refine (response_coarse hd hH h0 ht hg h.nonneg hN p).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg p))
  rw [Real.rpow_neg hN.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hb := (Real.rpow_le_rpow hN.le hn hδ.le).trans
    (Real.rpow_le_rpow_of_exponent_le h₀ hδ')
  refine le_trans ?_ (le_add_of_nonneg_left hC.le)
  exact mul_le_mul (add_le_add_left (pow_le_pow_left₀ hN.le hn 2) _) hb
    (by positivity) (by linarith [sq_nonneg N₀])

lemma frequency_dilation (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {k u : ℝ} (hk : k ≠ 0) (hu : 0 < u) :
    let N := u^(1/3:ℝ)*(|k|^(1/2:ℝ))⁻¹
    let p := u^(2/3:ℝ)
    (charFun (rescaledFrequency hH h0 ht k) u).re = chargeCos q (p/N^2) (N^3) := by
  intro N p
  have hp : 0 < p := by unfold p; positivity
  have hk' := abs_pos.mpr hk
  rw [rescaledFrequency_charFun,Complex.ofReal_re]
  unfold N
  rw [mul_pow,mul_pow,scale_square hu,scale_cube hu]
  congr 1
  unfold p
  field_simp

lemma frequency_dilation_rate {k u : ℝ} (hk : k ≠ 0) (hu : 0 < u) (C δ : ℝ) :
    (u^(2/3:ℝ))^2 * (C * (u^(1/3:ℝ)*(|k|^(1/2:ℝ))⁻¹)^(-δ)) =
      C*|k|^(δ/2)*u^((4-δ)/3) := by
  have hk' := abs_pos.mpr hk
  rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_mul hu.le,← Real.rpow_mul hk'.le,← Real.rpow_mul_natCast hu.le,
    show 1/2 * -δ = -(δ/2) by ring,Real.rpow_neg hk'.le,inv_inv,
    show (4-δ)/3 = 2/3*((2:ℕ):ℝ) + 1/3*(-δ) by push_cast; ring,Real.rpow_add hu]
  ring

theorem StrongLimit.frequency_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ c →
      ∀ k : ℝ, k ≠ 0 → ∀ u : ℝ, 0 < u →
        |(charFun (rescaledFrequency hH h0 ht k) u).re - frequencyResponse G u| ≤
          C*|k|^(δ/2)*u^((4-δ)/3) := by
  obtain ⟨c,C,hc,hC,he⟩ := h.all_response_rate hd hH h0 ht
  refine ⟨c,C,hc,hC,?_⟩
  intro δ hδ hδ' k hk u hu
  have hk' := abs_pos.mpr hk
  rw [frequency_dilation hH h0 ht hk hu,frequencyResponse,abs_of_pos hu,
    ← frequency_dilation_rate hk hu C δ]
  exact he δ hδ hδ' _ (by positivity) _

end Kpz.Profile
