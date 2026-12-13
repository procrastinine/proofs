module

public import Kpz.Profile.WaveUniformSegment
public import Kpz.Profile.WaveUniformDrift

/-!
# Comparing clocks at steps of comparable size

After the constant term in the kernel has been removed, the linear
term in either secant is independent of the step. Bounding the rest
by the square of the radius gives the drift estimate.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Segment

variable {d H h t s l : ℝ} {e : ℝ → ℝ}

variable {R z : ℝ}

def secant (R z u : ℝ) := (kernel R z u - kernel R z 0)/u

private lemma denominator (hR : 0 < R) (hz : |z| ≤ R) (ht : 0 < t)
    (h : R*t ≤ 1/2) :
    let P := 1 - 2*z*t + (R*t)^2
    1/4 ≤ P ∧ P ≤ 9/4 ∧ |P-1| ≤ 5/2*(R*t) := by
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hz).1 ht.le
  have hv := mul_le_mul_of_nonneg_right (abs_le.mp hz).2 ht.le
  have hh : 0 ≤ R*t := by positivity
  dsimp
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith only [hu,hv,hh,h,sq_nonneg (R*t),
    mul_nonneg (sub_nonneg.mpr h) hh]

private lemma expansion {u P : ℝ} (hp : 1/4 ≤ P) (hp' : P ≤ 9/4) (_hu : 0 ≤ u)
    (hu' : |P-1| ≤ 5/2*u) :
    |1/P^2 - 1 + 2*(P-1) - 2*u^2| ≤ 600*u^2 := by
  have hh : 0 < P := by linarith only [hp]
  have hs : (P-1)^2 ≤ (5/2*u)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
  have hq : (P-1)^2*(2*P+1)/P^2 ≤ 550*u^2 := by
    have hv : (1/4:ℝ)^2 ≤ P^2 := pow_le_pow_left₀ (by norm_num) hp 2
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul hs (show 2*P+1 ≤ 11/2 by linarith only [hp']) (by positivity)
      (by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_left hv (sq_nonneg u)]
  have he : 1/P^2 - 1 + 2*(P-1) = (P-1)^2*(2*P+1)/P^2 := by field_simp; ring
  rw [he,abs_le]
  constructor <;> linarith only [hq,sq_nonneg u,
    show 0 ≤ (P-1)^2*(2*P+1)/P^2 by positivity]

lemma deviation (hR : 0 < R) (hz : |z| ≤ R) (ht : 0 < t)
    (h : R*t ≤ 1/2) : |secant R z t - 4*z| ≤ 600*R^2*t := by
  obtain ⟨hp,hp',hu⟩ := denominator hR hz ht h
  have hi := expansion hp hp' (show 0 ≤ R*t by positivity) hu
  rw [secant,div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht,
    show kernel R z 0 = 1 by simp [kernel],kernel]
  convert hi using 1
  · congr 1; ring
  · ring

theorem drift (hR : 0 < R) (hz : |z| ≤ R) (hh : 0 < h) (hu : h ≤ H)
    (h' : R*H ≤ 1/2) : |secant R z h - secant R z H| ≤ 2000*H*R^2 := by
  have hH := hh.trans_le hu
  have h₁ := deviation hR hz hh ((mul_le_mul_of_nonneg_left hu hR.le).trans h')
  have h₂ := deviation hR hz hH h'
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (4*z) _).trans ?_
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (sq_nonneg R),
    show 0 ≤ H*R^2 by positivity]

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

/-- The disk estimate for two differences of momenta. The number
`A` bounds the secants, and `B` bounds the relative errors after
restoring the normalization of a single quotient. The family permits
one error function for each rank, point and pair of segments. -/
def ShortLaw (D : Cut Ω) (d : ℝ) : Prop :=
  ∀ h H, 0 < h → h ≤ H → H ≤ 1 → H/2 ≤ h →
    ∃ family : Set (ℝ → ℝ), (∀ e ∈ family, Relative e d H (log (2*d))) ∧
    ∀ A B : ℝ, 0 ≤ B →
    (∀ z, |z| ≤ radius H → |secant (radius H) z h - secant (radius H) z H| ≤ A) →
    (∀ e ∈ family, ∀ t ∈ Icc 0 (2/H), 16*t*e t/d ≤ B^2) →
    lpNorm (D.shifted h - D.shifted H) 2 D.ν ≤
      4/radius H * (40*log (2*d) + radius H^2*A + 2*radius H*B)

private lemma circle (hH : 0 < H) (hu : H ≤ 1) :
    0 < radius H ∧ radius H*H ≤ 1/2 ∧
      1/radius H = 2*H^(1/4:ℝ) ∧ H*radius H^3 = H^(1/4:ℝ)/8 := by
  have hi := Real.rpow_le_one hH.le hu (by norm_num : (0:ℝ) ≤ 3/4)
  unfold radius
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,← Real.rpow_add_one hH.ne',show -(1/4:ℝ)+1 = 3/4 by norm_num]
    exact div_le_div_of_nonneg_right hi (by norm_num)
  · rw [Real.rpow_neg hH.le]
    field_simp
  · rw [div_pow,← Real.rpow_mul_natCast hH.le,← mul_div_assoc,mul_comm H,
      ← Real.rpow_add_one hH.ne']
    norm_num

private lemma estimate (hH : 0 < H) (hu : H ≤ 1) (hd : 0 < d) (hl : 1 ≤ l) :
    let R := radius H
    4/R * (40*l + R^2*(2000*H*R^2) + 2*R*(10^5*l*error d H)) ≤
      10^7*l*(H^(1/4:ℝ)+error d H) := by
  obtain ⟨hr,_,hr',hr''⟩ := circle hH hu
  have hl₀ := zero_lt_one.trans_le hl
  have he := error_pos hd hH
  dsimp only
  rw [show 4/radius H * (40*l + radius H^2*(2000*H*radius H^2) +
      2*radius H*(10^5*l*error d H)) =
        160*l*(1/radius H) + 8000*(H*radius H^3) + 8*10^5*l*error d H by field_simp; ring,
    hr',hr'']
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ H^(1/4:ℝ)),
      show 0 ≤ l*error d H by positivity,show 0 ≤ H^(1/4:ℝ) by positivity]

theorem ShortLaw.comparable (hs : ShortLaw D d) (hd : Large d)
    (hh : 0 < h) (hh' : h ≤ H) (hu : H ≤ 1) (ht : H/2 ≤ h) :
    lpNorm (D.shifted h - D.shifted H) 2 D.ν ≤
      10^7*log (2*d)*(H^(1/4:ℝ)+error d H) := by
  have hp := hd.positive
  have hH := hh.trans_le hh'
  obtain ⟨hr,hr',_⟩ := circle hH hu
  have hl : 1 ≤ log (2*d) := by
    linarith only [hd.log_bound, Real.log_le_log hp (by linarith only [hp] : d ≤ 2*d)]
  have hl' := zero_lt_one.trans_le hl
  have he := error_pos hp hH
  obtain ⟨_,hₑ,hw⟩ := hs h H hh hh' hu ht
  refine (hw _ _ ?_
    (fun _ hz => drift hr hz hh hh' hr')
    (fun _ hi _ ht' => (hₑ _ hi).cost hp hH hu hl ht')).trans (estimate hH hu hp hl)
  positivity

end Segment

end Kpz.Profile.UniformColour.Certificate
