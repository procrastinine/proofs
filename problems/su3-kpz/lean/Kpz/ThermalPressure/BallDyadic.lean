import Mathlib

/-!
# Inverse square weights on small balls

An integral against the inverse square of the momentum is split into dyadic
shells. A function whose integral over the ball of radius `r` is at most
`r³`, up to a power of `log (1/r)`, has a finite integral of order `r₀` over
the ball of radius `r₀`. For a measure with mass at most `r` on every ball
of radius `r`, the inverse square has an integral of order `1/r₀` outside
the ball of radius `r₀`.
-/

noncomputable section

open Real MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Kpz.ThermalPressure.Ball

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n f : X → ℝ}

/-- The logarithmic factor at radius `r`. -/
def scaleLog (r : ℝ) : ℝ := 1 + log (1/r)

lemma scaleLog_one {r : ℝ} (hr : 0 < r) (h : r ≤ 1) : 1 ≤ scaleLog r := by
  have := Real.log_nonneg ((one_le_div hr).mpr h)
  unfold scaleLog
  linarith

lemma scaleLog_anti {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : scaleLog s ≤ scaleLog r := by
  unfold scaleLog
  have := Real.log_le_log (one_div_pos.mpr (hr.trans_le h)) (one_div_le_one_div_of_le hr h)
  linarith

/-- The sum of the powers of the logarithms over the dyadic scales. -/
def shellSum (q : ℕ) : ℝ := ∑' j : ℕ, ((j:ℝ)+1)^q * (1/2)^j

lemma shell_summable (q : ℕ) : Summable fun j : ℕ => ((j:ℝ)+1)^q * (1/2:ℝ)^j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) q (r := 1/2) (by norm_num)
  have h₁ := ((summable_nat_add_iff 1).mpr h).mul_left 2
  refine h₁.congr fun j => ?_
  push_cast
  rw [pow_succ]
  ring

lemma shellSum_nonneg (q : ℕ) : 0 ≤ shellSum q := tsum_nonneg fun _ => by positivity

lemma shell_log {r₀ : ℝ} (hr : 0 < r₀) (h : r₀ ≤ 1) (j : ℕ) :
    scaleLog (r₀*(1/2)^j) ≤ scaleLog r₀ * ((j:ℝ)+1) := by
  have h₁ := scaleLog_one hr h
  have h₂ : scaleLog (r₀*(1/2)^j) = scaleLog r₀ + j*log 2 := by
    unfold scaleLog
    have : 1/(r₀*(1/2)^j) = (1/r₀)*2^j := by
      rw [one_div_pow]; field_simp
    rw [this,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    ring
  have h₃ : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0:ℝ) ≤ j := Nat.cast_nonneg _
  rw [h₂]
  nlinarith [mul_le_mul_of_nonneg_left h₃ h₄]

/-- An integral against the inverse square over a small ball. -/
theorem inner_integral (hn : Measurable n) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hpos : ∀ᵐ x ∂μ, 0 < n x) {q : ℕ} {A r₀ : ℝ} (hr : 0 < r₀) (h1 : r₀ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ r, 0 < r → r ≤ r₀ → IntegrableOn f {x | n x ≤ r} μ ∧
      ∫ x in {x | n x ≤ r}, f x ∂μ ≤ A*r^3*scaleLog r^q) :
    IntegrableOn (fun x => f x / n x^2) {x | n x ≤ r₀} μ ∧
      ∫ x in {x | n x ≤ r₀}, f x / n x^2 ∂μ ≤ 4*shellSum q*(A*r₀*scaleLog r₀^q) := by
  obtain ⟨S,hS⟩ : ∃ S : ℕ → Set X, S = fun j => {x | r₀*(1/2)^(j+1) < n x ∧ n x ≤ r₀*(1/2)^j} :=
    ⟨_,rfl⟩
  have hL := scaleLog_one hr h1
  have hSm (j) : MeasurableSet (S j) := by
    rw [hS]
    exact (measurableSet_lt measurable_const hn).inter (measurableSet_le hn measurable_const)
  have hcover : {x | n x ≤ r₀} ≤ᵐ[μ] ⋃ j, S j := by
    filter_upwards [hpos] with x hx hx'
    have hx'' : n x ≤ r₀ := hx'
    obtain ⟨j,hj₁,hj₂⟩ := exists_nat_pow_near_of_lt_one (x := n x/r₀) (y := 1/2) (by positivity)
      ((div_le_one hr).mpr hx'') (by norm_num) (by norm_num)
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [hS]
    rw [lt_div_iff₀ hr] at hj₁
    rw [div_le_iff₀ hr] at hj₂
    constructor <;> linarith
  have hshell (j : ℕ) : ∫⁻ x in S j, ENNReal.ofReal (f x / n x^2) ∂μ ≤
      ENNReal.ofReal (4*(A*r₀*scaleLog r₀^q) * (((j:ℝ)+1)^q * (1/2)^j)) := by
    obtain ⟨r,hrj⟩ : ∃ r, r = r₀*(1/2)^j := ⟨_,rfl⟩
    have hr₁ : 0 < r := by rw [hrj]; positivity
    have hr₂ : r ≤ r₀ := by
      rw [hrj]; exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨hi,hb⟩ := h r hr₁ hr₂
    have hsub : S j ⊆ {x | n x ≤ r} := by
      rw [hS,hrj]; exact fun x hx => hx.2
    have hle : ∀ x ∈ S j, f x / n x^2 ≤ 4/r^2 * f x := by
      intro x hx
      rw [hS] at hx
      have h₁ : r/2 < n x := by
        have := hx.1
        rw [pow_succ] at this
        rw [hrj]; linarith
      have h₂ : (r/2)^2 ≤ n x^2 := pow_le_pow_left₀ (by positivity) h₁.le 2
      have h₃ : 0 < n x := (by positivity : 0 < r/2).trans h₁
      rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h₂ (hf₀ x)]
    calc _ ≤ ∫⁻ x in S j, ENNReal.ofReal (4/r^2 * f x) ∂μ :=
          setLIntegral_mono' (hSm j) fun x hx => ENNReal.ofReal_le_ofReal (hle x hx)
      _ ≤ ∫⁻ x in {x | n x ≤ r}, ENNReal.ofReal (4/r^2 * f x) ∂μ := lintegral_mono_set hsub
      _ = ENNReal.ofReal (∫ x in {x | n x ≤ r}, 4/r^2 * f x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
            (ae_of_all _ fun x => mul_nonneg (by positivity) (hf₀ x))).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          have h₁ := pow_le_pow_left₀ (zero_le_one.trans
            (scaleLog_one hr₁ (hr₂.trans h1))) (hrj ▸ shell_log hr h1 j) q
          calc _ ≤ 4/r^2*(A*r^3*(scaleLog r₀*((j:ℝ)+1))^q) := by
                refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
                exact mul_le_mul_of_nonneg_left (hrj ▸ h₁) (by positivity)
            _ = 4*(A*r*scaleLog r₀^q)*((j:ℝ)+1)^q := by
                rw [mul_pow]; field_simp
            _ = _ := by rw [hrj]; ring
  have htot : ∫⁻ x in {x | n x ≤ r₀}, ENNReal.ofReal (f x / n x^2) ∂μ ≤
      ENNReal.ofReal (4*shellSum q*(A*r₀*scaleLog r₀^q)) := by
    calc _ ≤ ∫⁻ x in ⋃ j, S j, ENNReal.ofReal (f x / n x^2) ∂μ := lintegral_mono_set' hcover
      _ ≤ ∑' j, ∫⁻ x in S j, ENNReal.ofReal (f x / n x^2) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (4*(A*r₀*scaleLog r₀^q) * (((j:ℝ)+1)^q * (1/2)^j)) :=
          ENNReal.tsum_le_tsum hshell
      _ = ENNReal.ofReal (∑' j : ℕ, 4*(A*r₀*scaleLog r₀^q) * (((j:ℝ)+1)^q * (1/2)^j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((shell_summable q).mul_left _)).symm
      _ = _ := by rw [tsum_mul_left]; congr 1; unfold shellSum; ring
  have hm : Measurable fun x => f x / n x^2 := hf.div (hn.pow_const 2)
  have h₀ (x) : 0 ≤ f x / n x^2 := div_nonneg (hf₀ x) (sq_nonneg _)
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h₀)]
    exact htot.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h₀) hm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal ?_ htot
    have := shellSum_nonneg q
    positivity

/-- The inverse square outside a ball. -/
theorem outer_integral [IsFiniteMeasure μ] (hn : Measurable n) {A r₀ : ℝ} (hr : 0 < r₀)
    (hA : 0 ≤ A) (h : ∀ r, 0 < r → μ.real {x | n x ≤ r} ≤ A*r) :
    IntegrableOn (fun x => 1 / n x^2) {x | r₀ < n x} μ ∧
      ∫ x in {x | r₀ < n x}, 1 / n x^2 ∂μ ≤ 4*A/r₀ := by
  obtain ⟨S,hS⟩ : ∃ S : ℕ → Set X, S = fun j => {x | r₀*2^j ≤ n x ∧ n x ≤ r₀*2^(j+1)} := ⟨_,rfl⟩
  have hSm (j) : MeasurableSet (S j) := by
    rw [hS]
    exact (measurableSet_le measurable_const hn).inter (measurableSet_le hn measurable_const)
  have hcover : {x | r₀ < n x} ⊆ ⋃ j, S j := by
    intro x hx
    have hx' : r₀ < n x := hx
    have hn₀ : 0 < n x := hr.trans hx'
    obtain ⟨j,hj₁,hj₂⟩ := exists_nat_pow_near_of_lt_one (x := r₀/n x) (y := 1/2) (by positivity)
      ((div_le_one hn₀).mpr hx'.le) (by norm_num) (by norm_num)
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [hS]
    rw [one_div_pow,div_lt_div_iff₀ (by positivity) hn₀,one_mul] at hj₁
    rw [one_div_pow,div_le_div_iff₀ hn₀ (by positivity),one_mul] at hj₂
    exact ⟨hj₂,hj₁.le⟩
  have hshell (j : ℕ) : ∫⁻ x in S j, ENNReal.ofReal (1 / n x^2) ∂μ ≤
      ENNReal.ofReal (2*A/r₀ * (1/2)^j) := by
    have hle : ∀ x ∈ S j, 1 / n x^2 ≤ 1/(r₀*2^j)^2 := by
      intro x hx
      rw [hS] at hx
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx.1 2)
    calc _ ≤ ∫⁻ _ in S j, ENNReal.ofReal (1/(r₀*2^j)^2) ∂μ :=
          setLIntegral_mono' (hSm j) fun x hx => ENNReal.ofReal_le_ofReal (hle x hx)
      _ = ENNReal.ofReal (1/(r₀*2^j)^2) * μ (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1/(r₀*2^j)^2) * ENNReal.ofReal (A*(r₀*2^(j+1))) := by
          gcongr
          rw [← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans (h _ (by positivity)))
          rw [hS]; exact fun x hx => hx.2
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_succ,one_div_pow]
          field_simp
          ring
  have hs : Summable fun j : ℕ => 2*A/r₀ * (1/2:ℝ)^j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htot : ∫⁻ x in {x | r₀ < n x}, ENNReal.ofReal (1 / n x^2) ∂μ ≤ ENNReal.ofReal (4*A/r₀) := by
    calc _ ≤ ∫⁻ x in ⋃ j, S j, ENNReal.ofReal (1 / n x^2) ∂μ := lintegral_mono_set hcover
      _ ≤ ∑' j, ∫⁻ x in S j, ENNReal.ofReal (1 / n x^2) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2*A/r₀ * (1/2)^j) := ENNReal.tsum_le_tsum hshell
      _ = ENNReal.ofReal (∑' j : ℕ, 2*A/r₀ * (1/2)^j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs).symm
      _ = _ := by
          rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; ring
  have hm : Measurable fun x => 1 / n x^2 := measurable_const.div (hn.pow_const 2)
  have h₀ (x) : 0 ≤ 1 / n x^2 := by positivity
  refine ⟨⟨hm.aestronglyMeasurable,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h₀)]
    exact htot.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h₀) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

end Kpz.ThermalPressure.Ball
