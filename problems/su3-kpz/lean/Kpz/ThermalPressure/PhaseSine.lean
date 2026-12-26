import Kpz.ThermalPressure.PhaseBand

/-!
# The sine test as a polynomial in rows

The sine of `t` times the deviation is the imaginary part of the product of
the exponential of `i t` times the frequency and of the exponential of
`-i t` times the band. The first factor is close to a word in the site row,
and the second, after a Riemann sum, to a product of normalized affine
functions of the rows and their conjugates. The imaginary part of the
product of these approximations is a polynomial in rows and conjugate rows
of modulus at most one, and its mean distance to the sine test is bounded.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators ENNReal ComplexConjugate
open Kpz.ThermalState.Fusion Set

namespace Kpz.ThermalPressure

namespace SineSymbol

open Riemann

/-- A normalized affine function of a unimodular number, close to `exp (-i s Im z)`. -/
def factor (s : ℝ) (z : ℂ) : ℂ :=
  (((Real.sqrt (1 + s^2))⁻¹ : ℝ) : ℂ) * (1 - (s/2 : ℝ) * z + (s/2 : ℝ) * conj z)

lemma factor_affine (s : ℝ) (z : ℂ) :
    1 - (s/2 : ℝ) * z + (s/2 : ℝ) * conj z = 1 - Complex.I * ((s * z.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

lemma factor_norm (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖factor s z‖ ≤ 1 := by
  have hs : 0 < Real.sqrt (1 + s^2) := Real.sqrt_pos.mpr (by positivity)
  have hy : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hz
  rw [factor,factor_affine,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs)]
  have h₁ : ‖1 - Complex.I * ((s * z.im : ℝ) : ℂ)‖ = Real.sqrt (1 + (s * z.im)^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [h₁,inv_mul_le_iff₀ hs,mul_one]
  refine Real.sqrt_le_sqrt ?_
  have : (s * z.im)^2 ≤ s^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by rw [← sq_abs]; nlinarith [abs_nonneg z.im])
  linarith

lemma factor_error {s : ℝ} (hs : |s| ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp (-(Complex.I * ((s * z.im : ℝ) : ℂ))) - factor s z‖ ≤ 2 * s^2 := by
  have hy : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hz
  set a := s * z.im
  have ha : |a| ≤ |s| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy
  have ha2 : a^2 ≤ s^2 := by rw [← sq_abs a,← sq_abs s]; nlinarith [abs_nonneg a]
  have hq : 0 < Real.sqrt (1 + s^2) := Real.sqrt_pos.mpr (by positivity)
  have hx : ‖-(Complex.I * (a : ℂ))‖ ≤ 1 := by
    rw [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have h₁ := Complex.norm_exp_sub_one_sub_id_le hx
  have hn : ‖-(Complex.I * (a : ℂ))‖ = |a| := by
    rw [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [hn] at h₁
  have h₂ : ‖1 - Complex.I * (a : ℂ)‖ = Real.sqrt (1 + a^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [factor,factor_affine]
  have he : Complex.exp (-(Complex.I * (a : ℂ))) - ((Real.sqrt (1 + s^2))⁻¹ : ℝ) *
      (1 - Complex.I * (a : ℂ)) = (Complex.exp (-(Complex.I * (a : ℂ))) - 1 -
        -(Complex.I * (a : ℂ))) + ((1 - (Real.sqrt (1 + s^2))⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (a : ℂ)) := by push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,h₂,Complex.norm_real,Real.norm_eq_abs]
  have hl : (Real.sqrt (1 + s^2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg s])
  have hl₀ : 0 ≤ 1 - (Real.sqrt (1 + s^2))⁻¹ := by linarith
  rw [abs_of_nonneg hl₀]
  have hsq : Real.sqrt (1 + a^2) ≤ Real.sqrt (1 + s^2) := Real.sqrt_le_sqrt (by linarith)
  have h₃ : (1 - (Real.sqrt (1 + s^2))⁻¹) * Real.sqrt (1 + a^2) ≤ Real.sqrt (1 + s^2) - 1 := by
    calc (1 - (Real.sqrt (1 + s^2))⁻¹) * Real.sqrt (1 + a^2)
        ≤ (1 - (Real.sqrt (1 + s^2))⁻¹) * Real.sqrt (1 + s^2) :=
          mul_le_mul_of_nonneg_left hsq hl₀
      _ = Real.sqrt (1 + s^2) - 1 := by field_simp
  have h₄ : Real.sqrt (1 + s^2) - 1 ≤ s^2 := by
    have : Real.sqrt (1 + s^2) ≤ 1 + s^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg s]
    linarith
  rw [sq_abs] at h₁
  linarith

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : RowIndex d → Ω → ℂ → ℂ} {b : RowIndex d × ℝ → ℝ} {M U T B Δ h t : ℝ} {r K : ℕ}
  {site : RowIndex d} {c : ThermalHierarchy.Flows}

/-- The weight of the Riemann cell `k` of the row `i`. -/
def cell (b : RowIndex d × ℝ → ℝ) (Δ : ℝ) (K : ℕ) (i : RowIndex d) (k : ℕ) : ℝ :=
  ∫ u in node Δ K k..node Δ K (k+1), b (i,u)

/-- The product of the factors approximating the exponential of `-i t` times the band. -/
def bandProd (F : RowIndex d → Ω → ℂ → ℂ) (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (t : ℝ)
    (w : Ω) : ℂ :=
  ∏ i ∈ rowSupport d M, ∏ k ∈ Finset.range (2*K), factor (t * cell b Δ K i k) (F i w (node Δ K k))

/-- The polynomial in rows approximating the sine test. -/
def symbol (F : RowIndex d → Ω → ℂ → ℂ) (site : RowIndex d) (c : ThermalHierarchy.Flows) (r : ℕ)
    (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (h t : ℝ) (w : Ω) : ℂ :=
  (Frequency.word c r (F site) h t w * bandProd F b M Δ K t w -
    conj (Frequency.word c r (F site) h t w * bandProd F b M Δ K t w)) / (2 * Complex.I)

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
lemma word_norm (hu : ∀ w (u : ℝ), ‖F site w u‖ = 1) (w : Ω) :
    ‖Frequency.word c r (F site) h t w‖ = 1 := by
  rw [Frequency.word,norm_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [norm_zpow,norm_mul,Complex.norm_conj,hu w,show (0:ℂ) = ((0:ℝ):ℂ) by simp,hu w]
  simp

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
lemma bandProd_norm (hu : ∀ i ∈ rowSupport d M, ∀ w (u : ℝ), ‖F i w u‖ = 1) (w : Ω) :
    ‖bandProd F b M Δ K t w‖ ≤ 1 := by
  rw [bandProd,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => factor_norm _ (hu i hi w _)

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
lemma symbol_norm (hs : ∀ w (u : ℝ), ‖F site w u‖ = 1)
    (hu : ∀ i ∈ rowSupport d M, ∀ w (u : ℝ), ‖F i w u‖ = 1) (w : Ω) :
    ‖symbol F site c r b M Δ K h t w‖ ≤ 1 := by
  have h₁ : ‖Frequency.word c r (F site) h t w * bandProd F b M Δ K t w‖ ≤ 1 := by
    rw [norm_mul,word_norm hs w,one_mul]
    exact bandProd_norm hu w
  rw [symbol,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  calc ‖_ - conj _‖ / 2 ≤ (‖Frequency.word c r (F site) h t w * bandProd F b M Δ K t w‖ +
        ‖conj (Frequency.word c r (F site) h t w * bandProd F b M Δ K t w)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 1 := by rw [Complex.norm_conj]; linarith

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
lemma bandProd_error (hp : ∀ i ∈ rowSupport d M, ∀ w, PhasePath (F i w))
    (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1) (w : Ω) :
    ‖Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ))) -
      bandProd F b M Δ K t w‖ ≤
      ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 := by
  have he : Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ))) =
      ∏ x ∈ rowSupport d M ×ˢ Finset.range (2*K),
        Complex.exp (-(Complex.I * ((t * cell b Δ K x.1 x.2 * (F x.1 w (node Δ K x.2)).im : ℝ) : ℂ))) := by
    rw [← Complex.exp_sum,BandSum.sum,Finset.mul_sum,Finset.sum_product]
    congr 1
    push_cast
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [cell]
    ring
  rw [he,bandProd,← Finset.prod_product (s := rowSupport d M) (t := Finset.range (2*K))
    (f := fun x => factor (t * cell b Δ K x.1 x.2) (F x.1 w (node Δ K x.2))),
    ← Finset.sum_product' (f := fun i k => 2 * (t * cell b Δ K i k)^2)]
  refine (norm_prod_sub_prod _ _ _ (fun x _ => ?_) (fun x hx => ?_)).trans
    (Finset.sum_le_sum fun x hx => ?_)
  · rw [Complex.norm_exp]
    simp
  · obtain ⟨hi,-⟩ := Finset.mem_product.mp hx
    exact factor_norm _ (PhaseEnergy.real_unit (hp x.1 hi w) _)
  · obtain ⟨hi,hk⟩ := Finset.mem_product.mp hx
    have := factor_error (hs x.1 hi x.2 hk) (PhaseEnergy.real_unit (hp x.1 hi w) (node Δ K x.2))
    rwa [mul_assoc] at this ⊢

lemma sin_eq (x : ℝ) : ((Real.sin x : ℝ) : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) - conj (Complex.exp (Complex.I * (x : ℂ)))) /
      (2 * Complex.I) := by
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  apply Complex.ext
  · simp [Complex.exp_re,Complex.exp_im,Complex.div_re,Complex.sin_ofReal_re]
    ring
  · simp [Complex.exp_re,Complex.exp_im,Complex.div_im]

lemma im_part_le (E σ : ℂ) :
    ‖(E - conj E) / (2 * Complex.I) - (σ - conj σ) / (2 * Complex.I)‖ ≤ ‖E - σ‖ := by
  have h₁ : (E - conj E) / (2 * Complex.I) - (σ - conj σ) / (2 * Complex.I) =
      ((E - σ) - conj (E - σ)) / (2 * Complex.I) := by rw [map_sub]; ring
  rw [h₁,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  calc ‖(E - σ) - conj (E - σ)‖ / 2 ≤ (‖E - σ‖ + ‖conj (E - σ)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = ‖E - σ‖ := by rw [Complex.norm_conj]; ring

lemma prod_bound (A Bx Bs W P : ℂ) (hB : ‖Bx‖ = 1) (hW : ‖W‖ = 1) :
    ‖A * Bx - W * P‖ ≤ ‖A - W‖ + ‖Bx - Bs‖ + ‖Bs - P‖ := by
  calc ‖A * Bx - W * P‖ = ‖(A - W) * Bx + W * ((Bx - Bs) + (Bs - P))‖ := by ring_nf
    _ ≤ ‖A - W‖ * ‖Bx‖ + ‖W‖ * (‖Bx - Bs‖ + ‖Bs - P‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        gcongr
        exact norm_add_le _ _
    _ = _ := by rw [hB,hW,mul_one,one_mul,← add_assoc]

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
/-- Pointwise error of the polynomial approximating the sine test. -/
lemma symbol_error (hps : ∀ w, PhasePath (F site w))
    (hp : ∀ i ∈ rowSupport d M, ∀ w, PhasePath (F i w))
    (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1) (w : Ω) :
    ‖((Real.sin (t * (frequency (F site) c r w - Cut.weighted (rowMeasure d) b (RowSum.angle F) w)) :
        ℝ) : ℂ) - symbol F site c r b M Δ K h t w‖ ≤
      ‖Complex.exp (Complex.I * ((t * frequency (F site) c r w : ℝ) : ℂ)) -
          Frequency.word c r (F site) h t w‖ +
        |t| * |Cut.weighted (rowMeasure d) b (RowSum.angle F) w - BandSum.sum F b M Δ K w| +
        ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 := by
  have hE : Complex.exp (Complex.I * ((t * (frequency (F site) c r w -
      Cut.weighted (rowMeasure d) b (RowSum.angle F) w) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * frequency (F site) c r w : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w : ℝ) :
        ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hB : ‖Complex.exp (-(Complex.I * ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w :
      ℝ) : ℂ)))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hBB : ‖Complex.exp (-(Complex.I * ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w :
      ℝ) : ℂ))) - Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ)))‖ ≤
      |t| * |Cut.weighted (rowMeasure d) b (RowSum.angle F) w - BandSum.sum F b M Δ K w| := by
    have := norm_exp_sub_exp (-(t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w))
      (-(t * BandSum.sum F b M Δ K w))
    have h₁ (x : ℝ) : Complex.I * ((-x : ℝ) : ℂ) = -(Complex.I * (x : ℂ)) := by push_cast; ring
    rw [h₁,h₁] at this
    refine this.trans (le_of_eq ?_)
    rw [← abs_mul,← abs_neg]; congr 1; ring
  rw [sin_eq,hE,symbol]
  refine (im_part_le _ _).trans ((prod_bound _ _
    (Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ)))) _ _ hB
    (word_norm (fun w u => PhaseEnergy.real_unit (hps w) u) w)).trans ?_)
  gcongr
  exact bandProd_error hp hs w

/-- The bound of the word, the band and the products in the mean error of the sine symbol. -/
def bound (μ : Measure Ω) (c : ThermalHierarchy.Flows) (r : ℕ) (b : RowIndex d × ℝ → ℝ)
    (M B Δ : ℝ) (K : ℕ) (h t : ℝ) : ℝ :=
  (|t| * ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h *
      ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) +
    ∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ) * h * PhaseEnergy.slope μ B) +
  |t| * ∑ i ∈ rowSupport d M, (μ.real univ * (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
      PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) +
  μ.real univ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2

omit [IsFiniteMeasure μ] in
lemma bound_nonneg (hB : 1 ≤ B) (hh : 0 ≤ h) (hΔ : 0 ≤ Δ) :
    0 ≤ bound μ c r b M B Δ K h t := by
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hsl : 0 ≤ PhaseEnergy.slope μ B := by
    have := Real.log_nonneg hB
    unfold PhaseEnergy.slope
    positivity
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun j _ => ?_)) (Finset.sum_nonneg fun k _ => by positivity))
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => ?_))) ?_
  · have := PhaseEnergy.jetCost_nonneg (j+r+1)
    have : (1:ℝ) ≤ B := hB
    positivity
  · have h₃ : 0 ≤ ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)| :=
      setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
    have h₄ : 0 ≤ ∫ u, |b (i,u)| := integral_nonneg fun u => abs_nonneg _
    positivity
  · exact mul_nonneg hm (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity)

omit [IsFiniteMeasure μ] in
lemma bound_mono {τ : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h) (hΔ : 0 ≤ Δ) (ht : |t| ≤ τ) :
    bound μ c r b M B Δ K h t ≤ bound μ c r b M B Δ K h τ := by
  have hτ : |t| ≤ |τ| := ht.trans (le_abs_self τ)
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hsl : 0 ≤ PhaseEnergy.slope μ B := by
    have := Real.log_nonneg hB
    unfold PhaseEnergy.slope
    positivity
  have h₁ : 0 ≤ ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h *
      ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) := Finset.sum_nonneg fun j _ => by
    have := PhaseEnergy.jetCost_nonneg (j+r+1)
    have : (1:ℝ) ≤ B := hB
    positivity
  have h₂ : 0 ≤ ∑ i ∈ rowSupport d M, (μ.real univ * (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
      PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) := Finset.sum_nonneg fun i _ => by
    have h₃ : 0 ≤ ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)| :=
      setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
    have h₄ : 0 ≤ ∫ u, |b (i,u)| := integral_nonneg fun u => abs_nonneg _
    positivity
  have h₃ : ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 ≤
      ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (τ * cell b Δ K i k)^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow,mul_pow,← sq_abs t,← sq_abs τ]
    gcongr
  unfold bound
  gcongr

/-- The mean error of the polynomial approximating the sine test. -/
theorem sine_moment {q : ℕ} (hreg : ∀ i, RegularRow μ (F i))
    (hE : ∀ i ∈ rowSupport d M, PhaseEnergy μ (F i) T B) (hsite : site ∈ rowSupport d M)
    (hT : 1/2 ≤ T) (hb : BandBound M U q b) (hm : 2 ≤ M) (hU : 0 ≤ U) (hr : 1 ≤ r) (hh : 0 < h)
    (hK : Frequency.order c r * h ≤ PhaseEnergy.jetRadius (Frequency.order c r + 1))
    (hΔ : 0 ≤ Δ)
    (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1) :
    ∫⁻ w, ‖((Real.sin (t * (frequency (F site) c r w -
        Cut.weighted (rowMeasure d) b (RowSum.angle F) w)) : ℝ) : ℂ) -
        symbol F site c r b M Δ K h t w‖ₑ ∂μ ≤
      ENNReal.ofReal (bound μ c r b M B Δ K h t) := by
  have hps : ∀ w, PhasePath (F site w) := (hE site hsite).phase
  have hp : ∀ i ∈ rowSupport d M, ∀ w, PhasePath (F i w) := fun i hi => (hE i hi).phase
  have hang := RowSum.angle_measurable hreg
  have hy : Measurable fun w => Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
      BandSum.sum F b M Δ K w := by
    refine (Cut.measurable_weighted (rowMeasure d) hb.measurable hang).sub ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    exact (hang.comp (f := fun w => (w,(i,node Δ K k))) (measurable_id.prodMk
      measurable_const)).const_mul _
  set c₀ := ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
  have hpt (w : Ω) : ‖((Real.sin (t * (frequency (F site) c r w -
        Cut.weighted (rowMeasure d) b (RowSum.angle F) w)) : ℝ) : ℂ) -
        symbol F site c r b M Δ K h t w‖ₑ ≤
      ‖Complex.exp (Complex.I * ((t * frequency (F site) c r w : ℝ) : ℂ)) -
          Frequency.word c r (F site) h t w‖ₑ +
        ENNReal.ofReal |t| * ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
          BandSum.sum F b M Δ K w‖ₑ + ENNReal.ofReal c₀ := by
    rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal (symbol_error hps hp hs w)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) hc₀,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (abs_nonneg _),ofReal_norm_eq_enorm,Real.eNorm_eq_ofReal_abs]
  have hW := Frequency.word_moment (c := c) (hE site hsite) hT (hreg site).lift hr hh hK t
  have hBd := BandSum.band_moment hb hm hU hreg hE (by linarith) hΔ K
  calc ∫⁻ w, ‖((Real.sin (t * (frequency (F site) c r w -
        Cut.weighted (rowMeasure d) b (RowSum.angle F) w)) : ℝ) : ℂ) -
        symbol F site c r b M Δ K h t w‖ₑ ∂μ
      ≤ ∫⁻ w, (‖Complex.exp (Complex.I * ((t * frequency (F site) c r w : ℝ) : ℂ)) -
          Frequency.word c r (F site) h t w‖ₑ +
        ENNReal.ofReal |t| * ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
          BandSum.sum F b M Δ K w‖ₑ + ENNReal.ofReal c₀) ∂μ := lintegral_mono hpt
    _ = (∫⁻ w, ‖Complex.exp (Complex.I * ((t * frequency (F site) c r w : ℝ) : ℂ)) -
          Frequency.word c r (F site) h t w‖ₑ ∂μ) +
        ENNReal.ofReal |t| * (∫⁻ w, ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
          BandSum.sum F b M Δ K w‖ₑ ∂μ) + ENNReal.ofReal c₀ * μ univ := by
        rw [lintegral_add_right _ measurable_const,lintegral_add_right _ (hy.eNorm.const_mul _),
          lintegral_const_mul _ hy.eNorm,lintegral_const]
    _ ≤ ENNReal.ofReal (|t| * ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h *
          ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) +
          ∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ) * h * PhaseEnergy.slope μ B) +
        ENNReal.ofReal |t| * ENNReal.ofReal (∑ i ∈ rowSupport d M, (μ.real univ *
          (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
          PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|)) + ENNReal.ofReal c₀ * μ univ := by
        gcongr
    _ = ENNReal.ofReal (bound μ c r b M B Δ K h t) := by
        have hB := (hE site hsite).large
        have hsl := (hE site hsite).slope_nonneg
        have h₁ : 0 ≤ |t| * ∑ j ∈ c.support, |c j| * ((j+r:ℕ) * h *
            ((μ.real univ + PhaseEnergy.jetCost (j+r+1) * B)/2)) +
            ∑ k ∈ Finset.range (Frequency.order c r + 1), (k:ℝ) * h * PhaseEnergy.slope μ B := by
          refine add_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => ?_))
            (Finset.sum_nonneg fun k _ => by positivity)
          have := PhaseEnergy.jetCost_nonneg (j+r+1)
          positivity
        have h₂ : 0 ≤ ∑ i ∈ rowSupport d M, (μ.real univ *
            (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
            PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) := by
          refine Finset.sum_nonneg fun i _ => ?_
          have h₃ : 0 ≤ ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)| :=
            setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
          have h₄ : 0 ≤ ∫ u, |b (i,u)| := integral_nonneg fun u => abs_nonneg _
          positivity
        rw [bound,ENNReal.ofReal_add (add_nonneg h₁ (mul_nonneg (abs_nonneg _) h₂)) (by positivity),
          ENNReal.ofReal_add h₁ (mul_nonneg (abs_nonneg _) h₂),ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal (measure_ne_top μ univ),mul_comm (μ univ)]

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
/-- The symbol depends only on the values of the rows at the nodes of the word and the band. -/
lemma symbol_congr {G : RowIndex d → Ω → ℂ → ℂ} {w : Ω}
    (h₁ : ∀ k ∈ Finset.range (Frequency.order c r + 1),
      F site w ((k*h : ℝ) : ℂ) = G site w ((k*h : ℝ) : ℂ))
    (h₀ : F site w 0 = G site w 0)
    (h₂ : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      F i w (node Δ K k) = G i w (node Δ K k)) :
    symbol F site c r b M Δ K h t w = symbol G site c r b M Δ K h t w := by
  have hw : Frequency.word c r (F site) h t w = Frequency.word c r (G site) h t w := by
    unfold Frequency.word
    exact Finset.prod_congr rfl fun k hk => by rw [h₁ k hk,h₀]
  have hb : bandProd F b M Δ K t w = bandProd G b M Δ K t w := by
    unfold bandProd
    exact Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun k hk => by rw [h₂ i hi k hk]
  rw [symbol,symbol,hw,hb]

/-- The number of row factors in the word of the frequency. -/
def wordLength (c : ThermalHierarchy.Flows) (r : ℕ) (h t : ℝ) : ℕ :=
  ∑ k ∈ Finset.range (Frequency.order c r + 1), (⌊Frequency.weight c r h t k⌋).natAbs * 2

/-- The total weight of the product of the band factors. -/
def productWeight (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ rowSupport d M, ∏ k ∈ Finset.range (2*K),
    (Real.sqrt (1 + (t * cell b Δ K i k)^2))⁻¹ * (1 + |t * cell b Δ K i k|)

lemma productWeight_nonneg : 0 ≤ productWeight b M Δ K t :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

lemma floor_natAbs_le (x : ℝ) : (⌊x⌋).natAbs ≤ ⌊|x|⌋₊ + 1 := by
  have h₁ : ((⌊x⌋).natAbs : ℝ) ≤ |x| + 1 := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx),abs_of_nonneg hx]
      linarith [Int.floor_le x]
    · rw [abs_of_nonpos hx]
      have := Int.sub_one_lt_floor x
      rw [abs_le]
      constructor <;> linarith [Int.floor_le x]
  have h₂ : (⌊x⌋).natAbs ≤ ⌊|x| + 1⌋₊ := Nat.le_floor h₁
  rwa [Nat.floor_add_one (abs_nonneg x)] at h₂

/-- A bound on the length of the word, uniform for times of modulus at most `τ`. -/
def wordBound (c : ThermalHierarchy.Flows) (r : ℕ) (h τ : ℝ) : ℕ :=
  ∑ k ∈ Finset.range (Frequency.order c r + 1), (⌊τ * |Frequency.weight c r h 1 k|⌋₊ + 1) * 2

lemma wordLength_le {τ : ℝ} (ht : |t| ≤ τ) : wordLength c r h t ≤ wordBound c r h τ := by
  refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right 2 ?_
  refine (floor_natAbs_le _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
  have : Frequency.weight c r h t k = t * Frequency.weight c r h 1 k := by
    unfold Frequency.weight; ring
  rw [this,abs_mul]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

lemma productWeight_le {τ : ℝ} (ht : |t| ≤ τ) :
    productWeight b M Δ K t ≤
      Real.exp (τ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), |cell b Δ K i k|) := by
  rw [Finset.mul_sum,Real.exp_sum,productWeight]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun k _ => by positivity)
    fun i _ => ?_
  rw [Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
  have h₁ : (Real.sqrt (1 + (t * cell b Δ K i k)^2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))
  have h₂ : 1 + |t * cell b Δ K i k| ≤ Real.exp (τ * |cell b Δ K i k|) := by
    refine (Real.add_one_le_exp _).trans' ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (cell b Δ K i k))]
  calc (Real.sqrt (1 + (t * cell b Δ K i k)^2))⁻¹ * (1 + |t * cell b Δ K i k|)
      ≤ 1 * (1 + |t * cell b Δ K i k|) := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h₂

end SineSymbol

end Kpz.ThermalPressure
