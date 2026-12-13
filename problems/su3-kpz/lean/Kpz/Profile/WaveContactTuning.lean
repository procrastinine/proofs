import Kpz.Profile.WaveSmoothBound

/-!
# Choosing the rapidity cutoff for the fusion limit

The reciprocal radius is proportional to the dispersion, regularized
at order six in the inverse spatial scale. In the momentum band used
for comparison with the cut law the radius is at most the cube of the
scale. A fourth order approximation at the strip edge suffices on all
these windows.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Smear

variable {N D s W : ℝ}

def fusionRadius (N D : ℝ) := ⌊1/(300*(D+(N⁻¹)^6))⌋₊

lemma radius_band (hN : 0 < N) (hD : 1/(4*N^3) ≤ D) :
    (fusionRadius N D:ℝ) ≤ N^3 := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  refine (Nat.floor_le (by positivity : 0 ≤ 1/(300*(D+(N⁻¹)^6)))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have he := (div_le_iff₀ (by positivity : 0 < 4*N^3)).mp hD
  linarith [show 0 ≤ N^3*(N⁻¹)^6 by positivity]

lemma radius_price (hN : 10^8 ≤ N) (hD : 0 ≤ D) (hs : 1 ≤ s)
    (hd : D*(s+3) ≤ 1/1000) :
    let M := (fusionRadius N D:ℝ)
    1 ≤ M ∧ M ≤ N^6 ∧ D^2 ≤ 1/10048/(s+M)^2 ∧
      M⁻¹^2 ≤ 720000*((N⁻¹)^12+D^2) := by
  intro M
  let e := D+(N⁻¹)^6
  have hn : 0 < N := by linarith
  have he : 0 < e := by unfold e; positivity
  have hi : (N⁻¹)^6 ≤ 1/10^8 :=
    (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      (by decide : (6:ℕ) ≠ 0)).trans (by rw [inv_eq_one_div]; gcongr)
  have hd' : D ≤ 1/4000 := by nlinarith
  have hu : e ≤ 1/3000 := by unfold e; linarith
  have hr : M ≤ 1/(300*e) := Nat.floor_le (by positivity)
  have hp : 1/(300*e) < M+1 := Nat.lt_floor_add_one _
  have hM : 1 ≤ M := by
    have : 2 ≤ 1/(300*e) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hM' : 0 < M := by linarith
  have ha := (le_div_iff₀ (by positivity : 0 < 300*e)).mp hr
  have hs' : 0 < s := by linarith
  refine ⟨hM,hr.trans ?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hx : N^6*(N⁻¹)^6 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hn.ne',one_pow]
    unfold e
    linarith [mul_nonneg (pow_nonneg hn.le 6) hD]
  · have h₁ : D*M ≤ 1/300 := by
      unfold e at ha
      linarith [show 0 ≤ M*(N⁻¹)^6 by positivity]
    rw [le_div_iff₀ (by positivity),← mul_pow]
    have h₂ : D*(s+M) ≤ 1/200 := by linarith
    exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans (by norm_num)
  · have h₁ : M⁻¹ ≤ 600*e := by
      have hb := (div_lt_iff₀ (by positivity : 0 < 300*e)).mp hp
      rw [inv_eq_one_div,div_le_iff₀ hM']
      linarith [mul_le_mul_of_nonneg_right hM he.le]
    have h₂ : e^2 ≤ 2*((N⁻¹)^12+D^2) := by
      unfold e
      nlinarith [sq_nonneg (D-(N⁻¹)^6)]
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
    rw [mul_pow]
    linarith

lemma envelope_upper : envelope ≤ 1300 := by
  have he : exp π ≤ (3:ℝ)^4 := by
    have hh := Real.exp_le_exp.mpr (show π ≤ (4:ℕ) * (1:ℝ) by
      push_cast
      linarith [pi_lt_d2])
    rw [Real.exp_nat_mul] at hh
    exact hh.trans (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) 4)
  unfold envelope
  calc
    _ ≤ 4*4*(3:ℝ)^4 := by
      have h : π ≤ 4 := by linarith [pi_lt_d2]
      gcongr
    _ ≤ _ := by norm_num

lemma radius_loss (hn : 1 ≤ N) (hM' : W ≤ N^6)
    (he : W⁻¹^2 ≤ 720000*((N⁻¹)^12+D^2)) (x : ℝ) :
    2*W*(envelope*(N⁻¹)^30)+W⁻¹^2*(16*π*envelope*(1+x^2)) ≤
      10^12*(1+x^2)*((N⁻¹)^12+D^2) := by
  have hp := envelope_pos
  have hN : 0 < N := by linarith
  have hs : 0 ≤ (1+x^2)*((N⁻¹)^12+D^2) := by positivity
  have h₁ : 2*W*(envelope*(N⁻¹)^30) ≤ 2600*(1+x^2)*((N⁻¹)^12+D^2) := by
    calc
      _ ≤ 2*N^6*(1300*(N⁻¹)^30) := by
        have hh := envelope_upper
        gcongr
      _ = 2600*(N⁻¹)^24 := by field_simp; norm_num
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn)
          (by decide : 12 ≤ 24)).trans ((le_add_of_nonneg_right (sq_nonneg D)).trans
            (le_mul_of_one_le_left (by positivity) (by simp [sq_nonneg])))
  have h₂ : W⁻¹^2*(16*π*envelope*(1+x^2)) ≤
      720000*((N⁻¹)^12+D^2)*(16*4*1300*(1+x^2)) := by
    have hh := envelope_upper
    have hπ : π ≤ 4 := by linarith [pi_lt_d2]
    gcongr
  linarith

end Kpz.Profile.Cut.Smear
