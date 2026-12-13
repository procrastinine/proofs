module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment bounds for rank blocks

The scalar quantities below are operator norms or estimates on these
norms. Products cost a factor of two in the exponent, and a maximum over
a finite family costs its cardinality raised to the reciprocal exponent.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {p q : ℕ} {A B : ℝ}

structure Control (μ : Measure Ω) (p : ℕ) (X : Ω → ℝ) (A : ℝ) : Prop where
  finite : MemLp X p μ
  bound : lpNorm X p μ ≤ A

namespace Control

lemma nonneg (h : Control μ p X A) : 0 ≤ A := lpNorm_nonneg.trans h.bound

private lemma power_eq (hp : 0 < p) (hf : AEStronglyMeasurable X μ) :
    (lpNorm X p μ)^p = ∫ x, ‖X x‖^p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

theorem of_power (hp : 0 < p) (ha : 0 ≤ A) (hf : AEStronglyMeasurable X μ)
    (hi : Integrable (fun x => ‖X x‖^p) μ) (he : ∫ x, ‖X x‖^p ∂μ ≤ A^p) :
    Control μ p X A := by
  refine ⟨?_,?_⟩
  · apply (integrable_norm_rpow_iff hf (by positivity : (p:ℝ≥0∞) ≠ 0) (by simp)).mp
    simpa using hi
  rw [← pow_le_pow_iff_left₀ lpNorm_nonneg ha hp.ne',power_eq hp hf]
  exact he

theorem power (h : Control μ p X A) (hp : 0 < p) :
    Integrable (fun x => ‖X x‖^p) μ ∧ (∫ x, ‖X x‖^p ∂μ) ≤ A^p :=
  ⟨h.finite.integrable_norm_pow hp.ne',
    (power_eq hp h.finite.aestronglyMeasurable).symm.trans_le
      (pow_le_pow_left₀ lpNorm_nonneg h.bound p)⟩

theorem relax (h : Control μ p X A) (ha : A ≤ B) : Control μ p X B :=
  ⟨h.finite,h.bound.trans ha⟩

theorem restrict [IsProbabilityMeasure μ] (h : Control μ p X A) (hq : q ≤ p) :
    Control μ q X A := by
  have hp : (q:ℝ≥0∞) ≤ p := by exact_mod_cast hq
  exact ⟨h.finite.mono_exponent hp,(ENNReal.toReal_mono h.finite.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hp)).trans h.bound⟩

theorem mono (h : Control μ p X A) (hy : AEStronglyMeasurable Y μ)
    (he : ∀ᵐ x ∂μ, ‖Y x‖ ≤ ‖X x‖) : Control μ p Y A :=
  ⟨h.finite.mono hy he,(ENNReal.toReal_mono h.finite.eLpNorm_ne_top
    (eLpNorm_mono_ae hy he)).trans h.bound⟩


theorem const [IsProbabilityMeasure μ] (hp : 0 < p) (ha : 0 ≤ A) :
    Control μ p (fun _ => A) A := by
  refine ⟨memLp_const _,?_⟩
  rw [lpNorm_const' (by positivity) (by simp),Real.norm_of_nonneg ha]
  simp

theorem scale (h : Control μ p X A) (hb : 0 ≤ B) :
    Control μ p (fun x => B * X x) (B*A) := by
  refine ⟨h.finite.const_mul _,?_⟩
  change lpNorm (B • X) p μ ≤ B*A
  rw [lpNorm_const_smul]
  change ‖B‖ * lpNorm X p μ ≤ B*A
  rw [Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left h.bound hb

theorem add (h : Control μ p X A) (g : Control μ p Y B) (hp : 0 < p) :
    Control μ p (fun x => X x + Y x) (A+B) := by
  have hp' : (1:ℝ≥0∞) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  exact ⟨h.finite.add g.finite,(lpNorm_add_le (g:=Y) h.finite hp').trans
    (add_le_add h.bound g.bound)⟩

theorem mul (h : Control μ (2*p) X A) (g : Control μ (2*p) Y B) :
    Control μ p (fun x => X x * Y x) (A*B) := by
  let _ : ENNReal.HolderTriple (↑(2*p:ℕ)) (↑(2*p:ℕ)) (p:ℝ≥0∞) :=
    ⟨by rw [Nat.cast_mul,Nat.cast_ofNat,← two_mul, ENNReal.mul_inv (by simp) (by simp),
      ENNReal.mul_inv_cancel_left (by simp) (by simp)]⟩
  refine ⟨h.finite.mul g.finite,?_⟩
  have he := eLpNorm_smul_le_mul_eLpNorm (r:=(p:ℝ≥0∞)) h.finite.aestronglyMeasurable
    g.finite.aestronglyMeasurable (p:=↑(2*p:ℕ)) (q:=↑(2*p:ℕ))
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top h.finite.eLpNorm_ne_top
    g.finite.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul] at hb
  exact hb.trans (mul_le_mul h.bound g.bound lpNorm_nonneg h.nonneg)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ} {C : ι → ℝ}
    (hp : 0 < p) (h : ∀ i ∈ s, Control μ p (f i) (C i)) :
    Control μ p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  have hi := fun i h' => (h i h').finite
  have hp' : (1:ℝ≥0∞) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  refine ⟨memLp_finsetSum _ hi,?_⟩
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext; simp]
  exact (lpNorm_sum_le hi hp').trans (Finset.sum_le_sum fun i h' => (h i h').bound)

/-- A measurable bound by a maximum only needs an almost sure
choice of a dominating index, with no measurability of the choice. -/
theorem of_choice {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hp : 0 < p) (h : ∀ i, Control μ p (f i) A)
    (hy : AEStronglyMeasurable Y μ) (hu : ∀ᵐ x ∂μ, ∃ i, ‖Y x‖ ≤ ‖f i x‖)
    (hb : 0 ≤ B) (hc : Fintype.card ι * A^p ≤ B^p) :
    Control μ p Y B := by
  have hi i := (h i).power hp
  have he : ∀ᵐ x ∂μ, ‖Y x‖^p ≤ ∑ i, ‖f i x‖^p := by
    filter_upwards [hu] with x hx
    obtain ⟨i,hi⟩ := hx
    exact (pow_le_pow_left₀ (norm_nonneg _) hi p).trans
      (Finset.single_le_sum (f:=fun j => ‖f j x‖^p) (fun _ _ => by positivity)
        (Finset.mem_univ i))
  have hs := integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  refine of_power hp hb hy (hs.mono' (hy.norm.pow _) ?_) ?_
  · filter_upwards [he] with x hx
    rwa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y x‖^p)]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hs he).trans
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hi i).2))
  simpa using hc

end Control

end Kpz.Profile.UniformColour.Certificate.Square

