import Kpz.Profile.WaveEntire

/-!
# A quantitative modulus from a sequence of finite waves

At level j the available spatial radius grows like 2^j times a cubic
polynomial, while the approximation error decreases like 2^(-j) times
a polynomial of degree seven. The difference between consecutive approximants
therefore has a Lipschitz constant of order (1+j)^10. Summing up to the
scale of a prescribed separation gives a near-Lipschitz bound.
-/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile

def waveRadius (A : ℝ) (j : ℕ) : ℝ := A*2^j*((j:ℝ)+1)^3

def waveError (A : ℝ) (j : ℕ) : ℝ := A*((j:ℝ)+1)^7/2^j

/-- Uniform approximation on all real momenta, including zero. -/
def DyadicResolution (G : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, ∃ g : ℝ → ℝ, FiniteWave g (waveRadius A j) ∧
    ∀ p, |G p - g p| ≤ waveError A j

variable {A B : ℝ} {G : ℝ → ℝ}

lemma waveRadius_mono (hA : 0 < A) (j : ℕ) : waveRadius A j ≤ waveRadius A (j+1) := by
  unfold waveRadius
  gcongr <;> norm_num

lemma log_index_bound {j : ℕ} {x : ℝ} (hx : (2:ℝ)^j ≤ x) : (j:ℝ) ≤ 2*log x := by
  have hl : (1:ℝ)/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  have hu := log_le_log (by positivity) hx
  rw [log_pow] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)]

private lemma dyadic_step (hA : 1 ≤ A) {j : ℕ} {g₀ g₁ : ℝ → ℝ}
    (h₀ : FiniteWave g₀ (waveRadius A j)) (h₁ : FiniteWave g₁ (waveRadius A (j+1)))
    (e₀ : ∀ p, |G p - g₀ p| ≤ waveError A j)
    (e₁ : ∀ p, |G p - g₁ p| ≤ waveError A (j+1)) (p y : ℝ) :
    |(g₁ p - g₀ p) - (g₁ y - g₀ y)| ≤ 9*A^2*((j:ℝ)+2)^10*|p-y| := by
  have ha := zero_lt_one.trans_le hA
  have hh := h₁.entire.sub (h₀.entire.increase (waveRadius_mono ha j))
  have hs (p : ℝ) : |g₁ p-g₀ p| ≤ waveError A (j+1) + waveError A j := by
    refine (abs_sub_le _ (G p) _).trans (add_le_add ?_ (e₀ p))
    rw [abs_sub_comm]
    exact e₁ p
  have hr : 0 < waveRadius A (j+1) := by unfold waveRadius; positivity
  have he : 0 < waveError A (j+1) + waveError A j := by unfold waveError; positivity
  refine (hh.variation hr he hs p y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hb : waveError A j ≤ A*((j:ℝ)+2)^7 / 2^j := by
    unfold waveError
    gcongr
    norm_num
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hb (waveError A (j+1)))
    (by positivity : 0 ≤ 3*waveRadius A (j+1))).trans_eq ?_
  unfold waveError waveRadius
  push_cast
  rw [pow_succ]
  field_simp
  ring

private lemma dyadic_variation (hA : 1 ≤ A) (hB : 1 ≤ B) (hG : ∀ p, |G p| ≤ B)
    {g : ℕ → ℝ → ℝ} (h : ∀ j, FiniteWave (g j) (waveRadius A j))
    (e : ∀ j p, |G p - g j p| ≤ waveError A j) (j : ℕ) (p y : ℝ) :
    |g j p - g j y| ≤ 9*A*(A+B)*((j:ℝ)+1)^11*|p-y| := by
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  induction j with
  | zero =>
    have h₀ (p : ℝ) : |g 0 p| ≤ A+B := by
      have he := e 0 p
      norm_num [waveError] at he
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp he,abs_le.mp (hG p)]
    refine ((h 0).entire.variation (by simpa [waveRadius] using ha)
      (by positivity : 0 < A+B) h₀ p y).trans ?_
    norm_num [waveRadius]
    gcongr
    linarith
  | succ j ih =>
    have hd := dyadic_step hA (h j) (h (j+1)) (e j) (e (j+1)) p y
    have ht : |g (j+1) p - g (j+1) y| ≤ |g j p - g j y| +
        |(g (j+1) p-g j p) - (g (j+1) y-g j y)| := by
      exact (le_of_eq (congrArg abs (by ring : g (j+1) p - g (j+1) y =
        (g j p - g j y) + ((g (j+1) p - g j p) - (g (j+1) y - g j y))))).trans
        (abs_add_le _ _)
    refine ht.trans ((add_le_add ih hd).trans ?_)
    rw [← add_mul, Nat.cast_succ, show (j:ℝ)+1+1 = j+2 by ring]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh : ((j:ℝ)+1)^11 ≤ ((j:ℝ)+1)*((j:ℝ)+2)^10 := by
      rw [show ((j:ℝ)+1)^11 = ((j:ℝ)+1)*((j:ℝ)+1)^10 by ring]
      gcongr
      norm_num
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 9*A*(A+B)),
      show 0 ≤ 9*A*B*((j:ℝ)+2)^10 by positivity]

/-- A global logarithmic modulus at separations at most one. -/
theorem DyadicResolution.modulus (h : DyadicResolution G) (hB : 1 ≤ B)
    (hG : ∀ p, |G p| ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p - G y| ≤ L*|p-y| *(1+log |p-y|⁻¹)^11 := by
  obtain ⟨A,hA,hr⟩ := h
  choose g hg he using hr
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  refine ⟨(9*A*(A+B)+4*A)*2^11, by positivity, fun p y hu => ?_⟩
  by_cases hpy : p = y
  · simp [hpy]
  let z := |p-y|
  have hz : 0 < z := abs_pos.mpr (sub_ne_zero.mpr hpy)
  have hz' : 1 ≤ z⁻¹ := one_le_inv₀ hz |>.mpr hu
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hz' (by norm_num : (1:ℝ) < 2)
  have hj₁ : (j:ℝ)+1 ≤ 2*(1+log z⁻¹) := by linarith only [log_index_bound hj]
  have hj₂ : waveError A j ≤ 2*A*z*((j:ℝ)+1)^11 := by
    have hr : 1/(2:ℝ)^j ≤ 2*z := by
      rw [pow_succ,inv_lt_iff_one_lt_mul₀ hz] at hj'
      rw [div_le_iff₀ (by positivity)]
      linarith
    unfold waveError
    calc
      _ = 1/(2:ℝ)^j * A * ((j:ℝ)+1)^7 := by ring
      _ ≤ 2*z * A * ((j:ℝ)+1)^11 := by gcongr <;> norm_num
      _ = _ := by ring
  have hd := dyadic_variation hA hB hG hg he j p y
  have h₁ := (he j p).trans hj₂
  have h₂ := (he j y).trans hj₂
  calc
    _ ≤ (9*A*(A+B)+4*A)*z*((j:ℝ)+1)^11 := by
      change |g j p - g j y| ≤ _ * z at hd
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hd]
    _ ≤ (9*A*(A+B)+4*A)*z*(2*(1+log z⁻¹))^11 := by gcongr
    _ = _ := by change _ = _ * z * (1+log z⁻¹)^11; ring

end Kpz.Profile
