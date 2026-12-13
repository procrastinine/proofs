module

public import Kpz.Profile.WaveMomentumOuter
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The first mean of the field of row phases

The mass of a momentum annulus follows from the cost of a single
spatial character. Together with the single-row Gram estimate it
controls the imaginary part, including arbitrarily small widths.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {K L : ℝ}
    {d : ℕ} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

private lemma chord_lower {p : ℝ} (hk : 0 < K) (hp : |p| ∈ Ioc (K/2) K) :
    1 ≤ 16*‖1-phase ((1/K)*p)‖^2 := by
  let u := (1/K)*p
  have hu : |u| = |p|/K := by
    dsimp [u]
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/K),one_div,div_eq_inv_mul]
  have h₁ : 1/2 ≤ |u| := by rw [hu,le_div_iff₀ hk]; linarith only [hp.1]
  have h₂ : |u| ≤ π := by
    rw [hu]
    exact ((div_le_one hk).mpr hp.2).trans (by linarith only [Real.pi_gt_three])
  have hx := Real.cos_le_one_sub_mul_cos_sq h₂
  have hπ : 1/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.pi_pos,Real.pi_lt_d2]
  have hu' : 1/4 ≤ u^2 := by nlinarith only [h₁,sq_abs u]
  have hc := mul_le_mul hπ hu' (by norm_num) (by positivity)
  change 1 ≤ 16*‖1-phase u‖^2
  rw [show (1:ℂ) = phase 0 by simp [phase],chord,zero_sub,Real.cos_neg]
  linarith only [hc,hx]

lemma annulus_mass (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hu : UnitCost D) (hk : 0 < K) :
    IntegrableOn (fun _ => (1:ℝ)) (annulus D K) D.ν ∧
    (∫ _ in annulus D K, (1:ℝ) ∂D.ν) ≤ 16/K := by
  have ha : MeasurableSet (annulus D K) :=
    (continuous_abs.measurable.comp (hp 0)) measurableSet_Ioc
  have hc := single hp hs hu 0 (by positivity : 0 < 1/K)
  have hj := (Integrable.of_integral_ne_zero (hc.trans_ne (by positivity))).const_mul (16:ℝ)
  have hb : ∀ᵐ y ∂D.ν.restrict (annulus D K), (1:ℝ) ≤ 16*‖1-phase (1/K*D.p 0 y)‖^2 :=
    (ae_restrict_mem ha).mono fun _ hy => chord_lower hk hy
  have hi : Integrable (fun _ => (1:ℝ)) (D.ν.restrict (annulus D K)) :=
    hj.restrict.mono' aestronglyMeasurable_const (by simpa using hb)
  refine ⟨hi,(integral_mono_ae hi hj.restrict hb).trans ?_⟩
  apply (setIntegral_le_integral hj (.of_forall (fun _ => by positivity))).trans_eq
  rw [integral_const_mul,hc]
  ring

private lemma imaginary_young {z : ℂ} (hu : ‖z‖ = 1) {b : ℝ} (hb : 0 < b) :
    |z.im| ≤ b + (1-z.re)/b := by
  have h := Complex.sq_norm z
  rw [hu,Complex.normSq_apply] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hb]
  nlinarith only [h,sq_nonneg (z.re-1),sq_nonneg (b-|z.im|),sq_abs z.im,sq_nonneg b]

private lemma row_scaled (z : ℝ × ℝ) :
    rowSize (2*z.1,z.2) ≤ 16*(z.1*radius z)^2 := by
  rw [mul_pow,radius,Real.sq_sqrt (by positivity)]
  simp only [rowSize]
  nlinarith only [mul_nonneg (sq_nonneg z.1) (sq_nonneg z.2)]

lemma Gram.imaginary (h : Gram D F L) (hl : 0 ≤ L)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hk : 0 < K) (i : Fin (d-1)) (z : ℝ × ℝ)
    (hz : z.1 ∈ Ioc (0:ℝ) (1/2)) :
    let u := fun y => (F y i (2*z.1,z.2)).im
    IntegrableOn u (annulus D K) D.ν ∧
      (∫ y in annulus D K, |u y| ∂D.ν) ≤ 16*(1+L)*(z.1*radius z) := by
  intro u
  have hy := hz.1
  have hr : 0 < radius z := sqrt_pos_of_pos (by positivity)
  let b := K*(z.1*radius z)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hj,hj'⟩ := annulus_mass hp hs hc hk
  obtain ⟨hi,hi'⟩ := h K hk i (2*z.1,z.2) ⟨by dsimp; positivity,by dsimp; linarith [hz.2]⟩
  let ν := D.ν.restrict (annulus D K)
  let v := fun y => 1-(F y i (2*z.1,z.2)).re
  have hi₁ : Integrable v ν := hi
  have hi₂ : Integrable (fun _ => (1:ℝ)) ν := hj
  have hi₃ : Integrable (fun y => b + v y/b) ν := by
    have h₂ : Integrable (fun _ => b) ν := by simpa using hi₂.const_mul b
    exact h₂.add (hi₁.div_const b)
  have h₀ (y : Ω) : |u y| ≤ b+v y/b := imaginary_young (hu _ _ _) hb
  have h₁ : Measurable u := Complex.continuous_im.measurable.comp ((hm i).comp measurable_prodMk_right)
  have hu' : Integrable u ν := hi₃.mono' h₁.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact h₀ y)
  refine ⟨hu',(integral_mono hu'.abs hi₃ h₀).trans ?_⟩
  have h₂ : Integrable (fun _ => b) ν := by simpa using hi₂.const_mul b
  have h₃ : (∫ _ : Ω, b ∂ν) = b*(∫ _ : Ω, (1:ℝ) ∂ν) := by rw [← integral_const_mul]; simp
  rw [integral_add h₂ (hi₁.div_const b),integral_div,h₃]
  have h₄ := hi'.trans (mul_le_mul_of_nonneg_left (row_scaled z) (by positivity))
  apply (add_le_add (mul_le_mul_of_nonneg_left hj' hb.le)
    (div_le_div_of_nonneg_right h₄ hb.le)).trans_eq
  dsimp [b]
  field_simp

/-- The total field uses the variable y = r/2, as in the source
estimate on the upper half-plane. -/
def totalField (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (y : Ω) (z : ℝ × ℝ) :=
  3/(2*(d:ℝ)) * ∑ i, (F y i (2*z.1,z.2)).im

theorem measurable_totalField
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2)) :
    Measurable (Function.uncurry (totalField F)) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  have hv : Measurable (fun z : Ω × (ℝ × ℝ) => (z.1,(2*z.2.1,z.2.2))) := by fun_prop
  exact Complex.continuous_im.measurable.comp ((hm i).comp hv)

theorem Gram.field (h : Gram D F L) (hd : 0 < d) (hl : 0 ≤ L)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hm : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) (hk : 0 < K) (z : ℝ × ℝ)
    (hz : z.1 ∈ Ioc (0:ℝ) (1/2)) :
    IntegrableOn (fun y => totalField F y z) (annulus D K) D.ν ∧
      (∫ y in annulus D K, |totalField F y z| ∂D.ν) ≤ 24*(1+L)*z.1*radius z := by
  let u := fun (i : Fin (d-1)) (y : Ω) => (F y i (2*z.1,z.2)).im
  let ν := D.ν.restrict (annulus D K)
  have hj (i) := h.imaginary hl hp hs hc hm hu hk i z hz
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (u i) ν := (hj i).1
  have hi' (i) (h : i ∈ Finset.univ) : Integrable (fun y => |u i y|) ν := (hi i h).abs
  have h₀ : 0 ≤ 3/(2*(d:ℝ)) := by positivity
  have h₁ := integrable_finsetSum _ hi
  refine ⟨h₁.const_mul _,?_⟩
  simp only [totalField,abs_mul,abs_of_nonneg h₀]
  rw [integral_const_mul]
  have hb := integral_mono h₁.abs (integrable_finsetSum _ hi')
    (fun y => Finset.abs_sum_le_sum_abs (fun i => u i y) _)
  rw [integral_finsetSum _ hi'] at hb
  have hb' := hb.trans (Finset.sum_le_sum fun i _ => (hj i).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb'
  have hz' := hz.1
  have hr : 0 ≤ radius z := sqrt_nonneg _
  have hcard : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  apply (mul_le_mul_of_nonneg_left
    (hb'.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) h₀).trans_eq
  field_simp
  ring

end Kpz.Profile.UniformColour.Certificate.Clock.Data
