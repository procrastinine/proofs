import Kpz.Lax.CohAlg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# The coherent-state measure and its moments (eq:coherent)

The manuscript averages over the `U(d)`-invariant measure `dξ` on the unit sphere. We use the
unnormalized coherent vectors `z ∈ ℂ^d` with `z_a = √(e_a) ω^{k_a}`, where `e = (e_a)` has the
product law `⊗_a e^{-x} dx` on `(0,∞)^d` (`mue`) and the phases `k ∈ (ℤ/N)^d` are uniform,
`ω = e^{2πi/N}`; `Ec N f` is the corresponding expectation.

* `Nice` — continuous functions of `e` with polynomial growth; they are integrable (`Nice.integrable`)
  and form a subalgebra (`niceSub`).
* `Ec_mono` — `E[|z|^{2n} z^α z̄^β] = δ_{αβ} α! (n+|α|+d-1)!/(|α|+d-1)!` for `α, β < N`.
* `Ec_zs` — the Wick count `E[z_w z̄_{w'}] = #{σ ∈ S_s : w ∘ σ = w'}` for words `w, w'` of length
  `s < N`, hence (`Ec_cohv`) `E[z^s (z^s)^*] = s!·1` on `Aux = Sym^s ℂ^d`, which is eq:coherent in
  the form `s! N_A τ_A(M) = E[⟨z^s, M z^s⟩]` (`ptrA_coh`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace Kpz.Lax

open Kpz.CurrentBound

/-! ### The radial measure `e^{-x} dx` on `(0,∞)` -/

/-- The density `e^{-x}`. -/
def expDen (x : ℝ) : ℝ≥0 := Real.toNNReal (Real.exp (-x))

lemma measurable_expDen : Measurable expDen :=
  (Real.measurable_exp.comp measurable_neg).real_toNNReal

/-- `e^{-x} dx` on `(0,∞)`. -/
def mu1 : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity (fun x => (expDen x : ℝ≥0∞))

lemma expDen_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℝ) (v : E) :
    expDen x • v = Real.exp (-x) • v := by
  rw [NNReal.smul_def, expDen, Real.coe_toNNReal _ (Real.exp_pos _).le]

lemma integral_mu1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂mu1 = ∫ x in Set.Ioi 0, Real.exp (-x) • f x := by
  rw [mu1, integral_withDensity_eq_integral_smul measurable_expDen]
  simp_rw [expDen_smul]

lemma integrable_mu1_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable f mu1 ↔ IntegrableOn (fun x => Real.exp (-x) • f x) (Set.Ioi 0) := by
  rw [mu1, integrable_withDensity_iff_integrable_smul measurable_expDen]
  simp_rw [expDen_smul]; rfl

lemma integrableOn_exp_neg : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 1) one_pos
  simpa using this

instance : IsProbabilityMeasure mu1 := by
  constructor
  rw [mu1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [show (fun x => (expDen x : ℝ≥0∞)) = fun x => ENNReal.ofReal (Real.exp (-x)) from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_exp_neg
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

/-- `∫ x^m e^{-x} dx = m!`, written with `x = (√x)²`. -/
lemma integral_mu1_pow (m : ℕ) : ∫ x, Real.sqrt x ^ (2 * m) ∂mu1 = (m.factorial : ℝ) := by
  rw [integral_mu1]
  have h := Real.Gamma_eq_integral (s := (m : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := hx
  simp only [smul_eq_mul]
  rw [pow_mul, Real.sq_sqrt hx'.le, add_sub_cancel_right, Real.rpow_natCast]

lemma one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have : 0 ≤ x ^ m := by positivity
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith
  · calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith

lemma integrable_mu1_poly (m : ℕ) : Integrable (fun x : ℝ => (1 + |x|) ^ m) mu1 := by
  rw [integrable_mu1_iff]
  have h1 := Real.GammaIntegral_convergent (s := 1) one_pos
  have h2 := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  have hg : IntegrableOn (fun x : ℝ => 2 ^ m * (Real.exp (-x) * x ^ ((1 : ℝ) - 1)
      + Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1))) (Set.Ioi 0) :=
    (h1.add h2).const_mul _
  refine hg.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : 0 < x := hx
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_self, Real.rpow_zero,
      add_sub_cancel_right, Real.rpow_natCast, abs_of_pos hx', mul_one]
    calc Real.exp (-x) * (1 + x) ^ m ≤ Real.exp (-x) * (2 ^ m * (1 + x ^ m)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le x hx'.le m) (Real.exp_pos _).le
      _ = _ := by ring

/-- The product measure `⊗_a e^{-x} dx` on `(0,∞)^d`. -/
def mue (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ => mu1)

/-! ### Continuous functions of polynomial growth -/

variable {d : ℕ}

/-- The weight `Π_a (1 + |e_a|)^m`. -/
def wtE (e : Fin d → ℝ) (m : ℕ) : ℝ := ∏ a, (1 + |e a|) ^ m

lemma one_le_wtE (e : Fin d → ℝ) (m : ℕ) : 1 ≤ wtE e m := by
  unfold wtE
  calc (1 : ℝ) = ∏ _a : Fin d, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun a _ => one_le_pow₀ (by linarith [abs_nonneg (e a)]))

lemma wtE_nonneg (e : Fin d → ℝ) (m : ℕ) : 0 ≤ wtE e m := zero_le_one.trans (one_le_wtE e m)

lemma wtE_mono (e : Fin d → ℝ) {m m' : ℕ} (h : m ≤ m') : wtE e m ≤ wtE e m' :=
  Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun a _ => pow_le_pow_right₀ (by linarith [abs_nonneg (e a)]) h)

lemma wtE_add (e : Fin d → ℝ) (m m' : ℕ) : wtE e (m + m') = wtE e m * wtE e m' := by
  unfold wtE; rw [← Finset.prod_mul_distrib]; simp_rw [pow_add]

/-- Continuous with polynomial growth. -/
def Nice (f : (Fin d → ℝ) → ℂ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∃ m : ℕ, ∀ e, ‖f e‖ ≤ C * wtE e m

lemma Nice.bound {f : (Fin d → ℝ) → ℂ} (hf : Nice f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ e, ‖f e‖ ≤ C * wtE e m := by
  obtain ⟨-, C, m, h⟩ := hf
  refine ⟨max C 0, le_max_right _ _, m, fun e => (h e).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (wtE_nonneg e m)

variable (d) in
/-- The subalgebra of nice functions. -/
def niceSub : Subalgebra ℂ ((Fin d → ℝ) → ℂ) where
  carrier := {f | Nice f}
  mul_mem' := by
    intro f g hf hg
    obtain ⟨Cf, hCf, mf, bf⟩ := Nice.bound hf
    obtain ⟨Cg, hCg, mg, bg⟩ := Nice.bound hg
    refine ⟨hf.1.mul hg.1, Cf * Cg, mf + mg, fun e => ?_⟩
    rw [Pi.mul_apply, norm_mul, wtE_add]
    calc ‖f e‖ * ‖g e‖ ≤ (Cf * wtE e mf) * (Cg * wtE e mg) :=
          mul_le_mul (bf e) (bg e) (norm_nonneg _) (mul_nonneg hCf (wtE_nonneg e mf))
      _ = _ := by ring
  add_mem' := by
    intro f g hf hg
    obtain ⟨Cf, hCf, mf, bf⟩ := Nice.bound hf
    obtain ⟨Cg, hCg, mg, bg⟩ := Nice.bound hg
    refine ⟨hf.1.add hg.1, Cf + Cg, max mf mg, fun e => ?_⟩
    rw [Pi.add_apply]
    have h1 := wtE_mono e (le_max_left mf mg)
    have h2 := wtE_mono e (le_max_right mf mg)
    calc ‖f e + g e‖ ≤ ‖f e‖ + ‖g e‖ := norm_add_le _ _
      _ ≤ Cf * wtE e mf + Cg * wtE e mg := add_le_add (bf e) (bg e)
      _ ≤ Cf * wtE e (max mf mg) + Cg * wtE e (max mf mg) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hCf) (mul_le_mul_of_nonneg_left h2 hCg)
      _ = _ := by ring
  algebraMap_mem' c := ⟨continuous_const, ‖c‖, 0, fun e => by
    simp [wtE, Algebra.algebraMap_eq_smul_one]⟩

lemma nice_iff {f : (Fin d → ℝ) → ℂ} : f ∈ niceSub d ↔ Nice f := Iff.rfl

lemma nice_const (c : ℂ) : Nice (fun _ : Fin d → ℝ => c) :=
  (niceSub d).algebraMap_mem c

lemma Nice.add {f g : (Fin d → ℝ) → ℂ} (hf : Nice f) (hg : Nice g) : Nice (fun e => f e + g e) :=
  (niceSub d).add_mem hf hg

lemma Nice.mul {f g : (Fin d → ℝ) → ℂ} (hf : Nice f) (hg : Nice g) : Nice (fun e => f e * g e) :=
  (niceSub d).mul_mem hf hg

lemma Nice.neg {f : (Fin d → ℝ) → ℂ} (hf : Nice f) : Nice (fun e => -f e) :=
  (niceSub d).neg_mem hf

lemma Nice.sub {f g : (Fin d → ℝ) → ℂ} (hf : Nice f) (hg : Nice g) : Nice (fun e => f e - g e) :=
  (niceSub d).sub_mem hf hg

lemma Nice.const_mul {f : (Fin d → ℝ) → ℂ} (c : ℂ) (hf : Nice f) : Nice (fun e => c * f e) :=
  (nice_const c).mul hf

lemma Nice.pow {f : (Fin d → ℝ) → ℂ} (hf : Nice f) (n : ℕ) : Nice (fun e => f e ^ n) :=
  (niceSub d).pow_mem hf n

lemma nice_sum {ι : Type*} (t : Finset ι) {f : ι → (Fin d → ℝ) → ℂ} (hf : ∀ i ∈ t, Nice (f i)) :
    Nice (fun e => ∑ i ∈ t, f i e) := by
  have := (niceSub d).sum_mem (t := t) (f := f) hf
  have he : (fun e => ∑ i ∈ t, f i e) = ∑ i ∈ t, f i := by
    funext e
    simp only [Finset.sum_apply]
  rw [he]
  exact this

lemma nice_prod {ι : Type*} (t : Finset ι) {f : ι → (Fin d → ℝ) → ℂ} (hf : ∀ i ∈ t, Nice (f i)) :
    Nice (fun e => ∏ i ∈ t, f i e) := by
  have := (niceSub d).prod_mem (t := t) (f := f) hf
  have he : (fun e => ∏ i ∈ t, f i e) = ∏ i ∈ t, f i := by
    funext e
    simp only [Finset.prod_apply]
  rw [he]
  exact this

lemma Nice.star {f : (Fin d → ℝ) → ℂ} (hf : Nice f) : Nice (fun e => star (f e)) := by
  obtain ⟨C, -, m, h⟩ := Nice.bound hf
  exact ⟨continuous_star.comp hf.1, C, m, fun e => by rw [norm_star]; exact h e⟩

lemma sqrt_le_one_add_abs (x : ℝ) : Real.sqrt x ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [abs_nonneg x, le_abs_self x]

lemma nice_sqrt (a : Fin d) : Nice (fun e : Fin d → ℝ => ((Real.sqrt (e a) : ℝ) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply a)), 1, 1,
    fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  refine (sqrt_le_one_add_abs (e a)).trans ?_
  unfold wtE
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), pow_one]
  have : 1 ≤ ∏ x ∈ Finset.univ.erase a, (1 + |e x|) ^ 1 := by
    calc (1 : ℝ) = ∏ _x ∈ Finset.univ.erase a, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun x _ => by rw [pow_one]; linarith [abs_nonneg (e x)])
  nlinarith [abs_nonneg (e a)]

lemma Nice.integrable {f : (Fin d → ℝ) → ℂ} (hf : Nice f) : Integrable f (mue d) := by
  obtain ⟨C, -, m, h⟩ := Nice.bound hf
  have hg : Integrable (fun e : Fin d → ℝ => C * wtE e m) (mue d) := by
    refine Integrable.const_mul ?_ C
    exact Integrable.fintype_prod (f := fun _ x => (1 + |x|) ^ m) (fun _ => integrable_mu1_poly m)
  exact hg.mono' hf.1.aestronglyMeasurable (Filter.Eventually.of_forall h)

/-! ### The coherent expectation -/

variable (N : ℕ)

/-- `E[f] = N^{-d} Σ_k ∫ f(e,k) dmue(e)`. -/
def Ec (f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ * ∑ k, ∫ e, f e k ∂(mue d)

/-- Real version of `Ec`. -/
def EcR (f : (Fin d → ℝ) → (Fin d → Fin N) → ℝ) : ℝ :=
  ((N : ℝ) ^ d)⁻¹ * ∑ k, ∫ e, f e k ∂(mue d)

variable {N}

/-- Niceness in `e` for every phase `k`. -/
def NiceK (f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ) : Prop := ∀ k, Nice (fun e => f e k)

lemma Ec_add {f g : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (hf : NiceK f) (hg : NiceK g) :
    Ec N (fun e k => f e k + g e k) = Ec N f + Ec N g := by
  unfold Ec
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _
  exact integral_add (hf k).integrable (hg k).integrable

lemma Ec_sub {f g : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (hf : NiceK f) (hg : NiceK g) :
    Ec N (fun e k => f e k - g e k) = Ec N f - Ec N g := by
  unfold Ec
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _
  exact integral_sub (hf k).integrable (hg k).integrable

lemma Ec_const_mul (c : ℂ) (f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ) :
    Ec N (fun e k => c * f e k) = c * Ec N f := by
  unfold Ec
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  ring

lemma Ec_mul_const (c : ℂ) (f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ) :
    Ec N (fun e k => f e k * c) = Ec N f * c := by
  simp_rw [mul_comm _ c]; exact Ec_const_mul c f

lemma Ec_sum {ι : Type*} (t : Finset ι) {f : ι → (Fin d → ℝ) → (Fin d → Fin N) → ℂ}
    (hf : ∀ i ∈ t, NiceK (f i)) :
    Ec N (fun e k => ∑ i ∈ t, f i e k) = ∑ i ∈ t, Ec N (f i) := by
  unfold Ec
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  exact integral_finsetSum t (fun i hi => (hf i hi k).integrable)

lemma Ec_congr {f g : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (h : ∀ e k, f e k = g e k) :
    Ec N f = Ec N g := by
  have : f = g := funext fun e => funext fun k => h e k
  rw [this]

lemma Ec_re {f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (hf : NiceK f) :
    (Ec N f).re = EcR N (fun e k => (f e k).re) := by
  unfold Ec EcR
  have : (((N : ℂ) ^ d)⁻¹) = ((((N : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; apply Finset.sum_congr rfl; intro k _
  exact (integral_re (hf k).integrable).symm

lemma norm_Ec_le (f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ) :
    ‖Ec N f‖ ≤ EcR N (fun e k => ‖f e k‖) := by
  unfold Ec EcR
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact norm_integral_le_integral_norm _

lemma EcR_mono {f g : (Fin d → ℝ) → (Fin d → Fin N) → ℝ} (hf : ∀ k, Integrable (fun e => f e k) (mue d))
    (hg : ∀ k, Integrable (fun e => g e k) (mue d)) (h : ∀ e k, f e k ≤ g e k) :
    EcR N f ≤ EcR N g := by
  unfold EcR
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact integral_mono (hf k) (hg k) (fun e => h e k)

lemma EcR_add {f g : (Fin d → ℝ) → (Fin d → Fin N) → ℝ} (hf : ∀ k, Integrable (fun e => f e k) (mue d))
    (hg : ∀ k, Integrable (fun e => g e k) (mue d)) :
    EcR N (fun e k => f e k + g e k) = EcR N f + EcR N g := by
  unfold EcR
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _
  exact integral_add (hf k) (hg k)

lemma EcR_const_mul (c : ℝ) (f : (Fin d → ℝ) → (Fin d → Fin N) → ℝ) :
    EcR N (fun e k => c * f e k) = c * EcR N f := by
  unfold EcR
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  ring

lemma NiceK.integrable_re {f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (hf : NiceK f) (k : Fin d → Fin N) :
    Integrable (fun e => (f e k).re) (mue d) := (hf k).integrable.re

lemma NiceK.integrable_norm {f : (Fin d → ℝ) → (Fin d → Fin N) → ℂ} (hf : NiceK f)
    (k : Fin d → Fin N) : Integrable (fun e => ‖f e k‖) (mue d) := (hf k).integrable.norm

/-! ### Matrix-valued expectations -/

/-- Entrywise expectation of a matrix-valued function. -/
def EcM {m m' : Type*} (F : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ) : Matrix m m' ℂ :=
  Matrix.of fun i j => Ec N (fun e k => F e k i j)

/-- All entries nice. -/
def NiceM {m m' : Type*} (F : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m' ℂ) : Prop :=
  ∀ i j, NiceK (fun e k => F e k i j)

lemma lin_expand {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (L : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) (X : Matrix m m ℂ) :
    L X = ∑ i, ∑ j, X i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

lemma EcM_lin {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (L : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) {F : (Fin d → ℝ) → (Fin d → Fin N) → Matrix m m ℂ}
    (hF : NiceM F) : EcM (fun e k => L (F e k)) = L (EcM F) := by
  ext p q
  simp only [EcM, of_apply]
  conv_rhs => rw [lin_expand L]
  have h : ∀ e k, L (F e k) p q = ∑ i, ∑ j, F e k i j * L (Matrix.single i j 1) p q := by
    intro e k
    rw [lin_expand L (F e k)]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  rw [Ec_congr (fun e k => h e k)]
  rw [Ec_sum _ (fun i _ => ?_)]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Ec_sum _ (fun j _ => ?_)]
    · apply Finset.sum_congr rfl; intro j _
      exact Ec_mul_const _ _
    · intro k; exact (hF i j k).mul (nice_const _)
  · intro k
    exact nice_sum _ (fun j _ => (hF i j k).mul (nice_const _))

/-! ### Phases and coherent vectors -/

variable (N) in
/-- `ω = e^{2πi/N}`. -/
def omg : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

lemma omg_prim (hN : 0 < N) : IsPrimitiveRoot (omg N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

lemma norm_omg (hN : 0 < N) : ‖omg N‖ = 1 := (omg_prim hN).norm'_eq_one hN.ne'

lemma omg_mul_star (hN : 0 < N) : omg N * star (omg N) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omg hN]; simp

variable (N) in
/-- The coherent vector `z_a = √(e_a) ω^{k_a}`. -/
def cz (e : Fin d → ℝ) (k : Fin d → Fin N) : Fin d → ℂ :=
  fun a => ((Real.sqrt (e a) : ℝ) : ℂ) * omg N ^ (k a : ℕ)

lemma nice_cz (k : Fin d → Fin N) (a : Fin d) : Nice (fun e => cz N e k a) :=
  (nice_sqrt a).mul (nice_const _)

lemma nice_star_cz (k : Fin d → Fin N) (a : Fin d) : Nice (fun e => star (cz N e k a)) :=
  (nice_cz k a).star

lemma nr_cz (hN : 0 < N) (e : Fin d → ℝ) (k : Fin d → Fin N) :
    nr (cz N e k) = ∑ a, Real.sqrt (e a) ^ 2 := by
  unfold nr cz
  apply Finset.sum_congr rfl; intro a _
  rw [norm_mul, norm_pow, norm_omg hN, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

lemma nice_nr [NeZero d] (k : Fin d → Fin N) : Nice (fun e => ((nr (cz N e k) : ℝ) : ℂ)) := by
  have : (fun e => ((nr (cz N e k) : ℝ) : ℂ)) = fun e => ∑ a, star (cz N e k a) * cz N e k a := by
    funext e; rw [nr_ofReal]
  rw [this]
  exact nice_sum _ (fun a _ => (nice_star_cz k a).mul (nice_cz k a))

/-- One-dimensional phase sum. -/
lemma phase_sum1 (hN : 0 < N) (a b : ℕ) (ha : a < N) (hb : b < N) :
    ∑ j : Fin N, (omg N ^ (j : ℕ)) ^ a * star ((omg N ^ (j : ℕ)) ^ b)
      = if a = b then (N : ℂ) else 0 := by
  set ζ := omg N ^ a * star (omg N) ^ b with hζ
  have hterm : ∀ j : ℕ, (omg N ^ j) ^ a * star ((omg N ^ j) ^ b) = ζ ^ j := by
    intro j
    rw [hζ, mul_pow, star_pow, star_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j a,
      mul_comm j b]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) N]
  have hω := omg_prim hN
  have hos := omg_mul_star hN
  split_ifs with hab
  · subst hab
    have : ζ = 1 := by rw [hζ, ← mul_pow, hos, one_pow]
    rw [this]; simp
  · have hζN : ζ ^ N = 1 := by
      rw [hζ, mul_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm b N, pow_mul, pow_mul,
        hω.pow_eq_one, ← star_pow, hω.pow_eq_one]
      simp
    have hζ1 : ζ ≠ 1 := by
      rcases lt_or_gt_of_ne hab with h | h
      · -- a < b: ζ = star ω^(b-a)
        have e : ζ = star (omg N ^ (b - a)) := by
          rw [hζ, star_pow]
          have : b = a + (b - a) := by omega
          conv_lhs => rw [this, pow_add, ← mul_assoc, ← mul_pow, hos, one_pow, one_mul]
        rw [e]
        intro h1
        have : omg N ^ (b - a) = 1 := by
          have := congrArg star h1; rwa [star_star, star_one] at this
        exact hω.pow_ne_one_of_pos_of_lt (by omega) (by omega) this
      · have e : ζ = omg N ^ (a - b) := by
          rw [hζ]
          have : a = (a - b) + b := by omega
          conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow, hos, one_pow, mul_one]
        rw [e]
        exact hω.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

/-- Multi-dimensional phase sum. -/
lemma phase_sum (hN : 0 < N) (α β : Fin d → ℕ) (hα : ∀ a, α a < N) (hβ : ∀ a, β a < N) :
    ∑ k : Fin d → Fin N, ∏ a, (omg N ^ (k a : ℕ)) ^ α a * star ((omg N ^ (k a : ℕ)) ^ β a)
      = if α = β then (N : ℂ) ^ d else 0 := by
  have hpu := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin N)))
    (fun (a : Fin d) (j : Fin N) => (omg N ^ (j : ℕ)) ^ α a * star ((omg N ^ (j : ℕ)) ^ β a))
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  simp_rw [phase_sum1 hN _ _ (hα _) (hβ _)]
  split_ifs with h
  · subst h; simp
  · obtain ⟨a, ha⟩ : ∃ a, α a ≠ β a := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-! ### Moments -/

variable (d) in
/-- `α! (n+|α|+d-1)!/(|α|+d-1)!`. -/
def Mom (n : ℕ) (α : Fin d → ℕ) : ℝ :=
  (∏ a, ((α a).factorial : ℝ)) * ((n + ∑ a, α a + d - 1).factorial : ℝ)
    / ((∑ a, α a + d - 1).factorial : ℝ)

/-- `α + δ_b`. -/
def bump (α : Fin d → ℕ) (b : Fin d) : Fin d → ℕ := fun a => α a + if a = b then 1 else 0

lemma bump_same (α : Fin d → ℕ) (b : Fin d) : bump α b b = α b + 1 := by simp [bump]

lemma bump_ne (α : Fin d → ℕ) {a b : Fin d} (h : a ≠ b) : bump α b a = α a := by simp [bump, h]

/-- `(Σ_a e_a)^n Π_a e_a^{α_a}`, with `e_a = (√e_a)²`. -/
def Fm (n : ℕ) (α : Fin d → ℕ) (e : Fin d → ℝ) : ℝ :=
  (∑ a, Real.sqrt (e a) ^ 2) ^ n * ∏ a, Real.sqrt (e a) ^ (2 * α a)

lemma nice_Fm (n : ℕ) (α : Fin d → ℕ) : Nice (fun e => ((Fm n α e : ℝ) : ℂ)) := by
  have : (fun e => ((Fm n α e : ℝ) : ℂ)) = fun e =>
      (∑ a, ((Real.sqrt (e a) : ℝ) : ℂ) ^ 2) ^ n * ∏ a, ((Real.sqrt (e a) : ℝ) : ℂ) ^ (2 * α a) := by
    funext e; simp [Fm]
  rw [this]
  exact (nice_sum _ fun a _ => (nice_sqrt a).pow 2).pow n |>.mul
    (nice_prod _ fun a _ => (nice_sqrt a).pow _)

lemma integrable_Fm (n : ℕ) (α : Fin d → ℕ) : Integrable (Fm n α) (mue d) := by
  have := (nice_Fm n α).integrable.re
  simpa using this

lemma Fm_succ (n : ℕ) (α : Fin d → ℕ) (e : Fin d → ℝ) :
    Fm (n + 1) α e = ∑ b, Fm n (bump α b) e := by
  unfold Fm
  rw [pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun a => Real.sqrt (e a) ^ (2 * α a))
      (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (fun a => Real.sqrt (e a) ^ (2 * (bump α b) a))
      (Finset.mem_univ b)]
  have h1 : ∀ a ∈ Finset.univ.erase b, Real.sqrt (e a) ^ (2 * (bump α b) a)
      = Real.sqrt (e a) ^ (2 * α a) := by
    intro a ha
    rw [bump_ne α (Finset.ne_of_mem_erase ha)]
  rw [Finset.prod_congr rfl h1, bump_same]
  ring

lemma Mom_zero (α : Fin d → ℕ) : Mom d 0 α = ∏ a, ((α a).factorial : ℝ) := by
  unfold Mom
  rw [zero_add, mul_div_assoc, div_self (by positivity), mul_one]

lemma Mom_succ [NeZero d] (n : ℕ) (α : Fin d → ℕ) :
    ∑ b, Mom d n (bump α b) = Mom d (n + 1) α := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  set S := ∑ a, α a with hS
  have hsum : ∀ b : Fin d, ∑ a, (bump α b) a = S + 1 := by
    intro b
    simp only [bump, Finset.sum_add_distrib, hS]
    simp
  have hprod : ∀ b : Fin d, ∏ a, (((bump α b) a).factorial : ℝ)
      = ((α b : ℝ) + 1) * ∏ a, ((α a).factorial : ℝ) := by
    intro b
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase _ (fun a => ((α a).factorial : ℝ)) (Finset.mem_univ b)]
    have h1 : ∀ a ∈ Finset.univ.erase b, (((bump α b) a).factorial : ℝ)
        = ((α a).factorial : ℝ) := by
      intro a ha
      rw [bump_ne α (Finset.ne_of_mem_erase ha)]
    rw [Finset.prod_congr rfl h1, bump_same, Nat.factorial_succ]
    push_cast; ring
  unfold Mom
  simp_rw [hsum, hprod]
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
  have hb : ∑ b : Fin d, ((α b : ℝ) + 1) = (S : ℝ) + d := by
    rw [Finset.sum_add_distrib, hS]; simp
  rw [hb]
  have e1 : n + (S + 1) + d - 1 = n + 1 + S + d - 1 := by omega
  have e2 : S + 1 + d - 1 = (S + d - 1) + 1 := by omega
  rw [e1, e2, Nat.factorial_succ]
  have e3 : ((S + d - 1 + 1 : ℕ) : ℝ) = (S : ℝ) + d := by
    have : S + d - 1 + 1 = S + d := by omega
    rw [this]; push_cast; ring
  push_cast [e3]
  have hpos : (0 : ℝ) < ((S + d - 1).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (S : ℝ) + d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  field_simp <;> ring

lemma integral_Fm [NeZero d] (n : ℕ) (α : Fin d → ℕ) : ∫ e, Fm n α e ∂(mue d) = Mom d n α := by
  induction n generalizing α with
  | zero =>
    rw [Mom_zero]
    have : Fm 0 α = fun e => ∏ a, (fun a x => Real.sqrt x ^ (2 * α a)) a (e a) := by
      funext e; simp [Fm]
    rw [this, mue, integral_fintype_prod_eq_prod (fun a x => Real.sqrt x ^ (2 * α a))]
    simp_rw [integral_mu1_pow]
  | succ n ih =>
    have : Fm (n + 1) α = fun e => ∑ b, Fm n (bump α b) e := funext (Fm_succ n α)
    rw [this, integral_finsetSum _ (fun b _ => integrable_Fm n _), ← Mom_succ]
    simp_rw [ih]

/-- The moment theorem: `E[|z|^{2n} z^α z̄^β] = δ_{αβ} α!(n+|α|+d-1)!/(|α|+d-1)!`. -/
theorem Ec_mono [NeZero d] (hN : 0 < N) (n : ℕ) (α β : Fin d → ℕ) (hα : ∀ a, α a < N)
    (hβ : ∀ a, β a < N) :
    Ec N (fun e k => ((nr (cz N e k) : ℝ) : ℂ) ^ n * ∏ a, cz N e k a ^ α a * star (cz N e k a) ^ β a)
      = if α = β then ((Mom d n α : ℝ) : ℂ) else 0 := by
  set G : (Fin d → ℝ) → ℝ := fun e =>
    (∑ a, Real.sqrt (e a) ^ 2) ^ n * ∏ a, Real.sqrt (e a) ^ (α a + β a) with hG
  set φ : (Fin d → Fin N) → ℂ := fun k =>
    ∏ a, (omg N ^ (k a : ℕ)) ^ α a * star ((omg N ^ (k a : ℕ)) ^ β a) with hφ
  have hpt : ∀ e k, ((nr (cz N e k) : ℝ) : ℂ) ^ n
      * ∏ a, cz N e k a ^ α a * star (cz N e k a) ^ β a = ((G e : ℝ) : ℂ) * φ k := by
    intro e k
    rw [nr_cz hN, hG, hφ]
    push_cast
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl; intro a _
    simp only [cz, star_mul', Complex.star_def, Complex.conj_ofReal, mul_pow, star_pow, pow_add]
    ring
  rw [Ec_congr hpt]
  unfold Ec
  simp_rw [integral_mul_const]
  rw [← Finset.mul_sum, hφ, phase_sum hN α β hα hβ]
  split_ifs with h
  · subst h
    have hGF : G = Fm n α := by
      funext e; simp only [hG, Fm, two_mul]
    rw [hGF, integral_complex_ofReal, integral_Fm]
    have : (N : ℂ) ^ d ≠ 0 := by exact_mod_cast pow_ne_zero d hN.ne'
    field_simp
  · simp

/-! ### The Wick count and eq:coherent -/

/-- Occupation numbers of a word. -/
def occ {s : ℕ} (w : Cfg d s) (x : Fin d) : ℕ := (Finset.univ.filter (fun i => w i = x)).card

lemma cnt_le {s : ℕ} (w : Cfg d s) (x : Fin d) : occ w x ≤ s := by
  unfold occ
  calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
    _ = s := by simp

lemma zs_eq_prod {s : ℕ} (z : Fin d → ℂ) (w : Cfg d s) : zs z w = ∏ x, z x ^ occ w x := by
  unfold zs occ
  rw [← Finset.prod_fiberwise_of_maps_to (g := w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl; intro x _
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]

lemma cnt_comp {s : ℕ} (w : Cfg d s) (σ : Equiv.Perm (Fin s)) : occ (w ∘ σ) = occ w := by
  funext x
  unfold occ
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simpa using hj

/-- `#{σ : w ∘ σ = w'} = δ_{n(w), n(w')} Π_x n_x(w)!`. -/
lemma card_perm_eq {s : ℕ} (w w' : Cfg d s) :
    Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'}
      = if occ w = occ w' then ∏ x, (occ w x).factorial else 0 := by
  split_ifs with h
  · -- a permutation `σ₀` with `w ∘ σ₀ = w'`
    have hc : ∀ x, Fintype.card {i // w' i = x} = Fintype.card {i // w i = x} := by
      intro x
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (congrFun h x).symm
    let e : ∀ x, {i // w' i = x} ≃ {i // w i = x} := fun x => Fintype.equivOfCardEq (hc x)
    let σ₀ : Equiv.Perm (Fin s) := ((Equiv.sigmaFiberEquiv w').symm.trans
      (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv w)
    have hσ₀ : w ∘ σ₀ = w' := by
      funext i
      simp only [Function.comp_apply, σ₀, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        Equiv.sigmaFiberEquiv_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
      exact (e (w' i) ⟨i, rfl⟩).2
    have hst := DomMulAct.stabilizer_card w
    have hcard : Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'}
        = Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w} := by
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulRight σ₀⁻¹) ?_)
      intro σ
      simp only [Equiv.coe_mulRight]
      constructor
      · intro hσ
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hσ, ← hσ₀, Function.comp_assoc,
          ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]
      · intro hσ
        have : σ = (σ * σ₀⁻¹) * σ₀ := by rw [mul_assoc, inv_mul_cancel, mul_one]
        rw [this, Equiv.Perm.coe_mul, ← Function.comp_assoc, hσ, hσ₀]
    rw [hcard, hst]
    apply Finset.prod_congr rfl; intro x _
    rw [Fintype.card_subtype]; rfl
  · rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨σ, hσ⟩
    apply h
    rw [← hσ, cnt_comp]

lemma nice_zs {s : ℕ} (k : Fin d → Fin N) (w : Cfg d s) : Nice (fun e => zs (cz N e k) w) :=
  nice_prod _ (fun i _ => nice_cz k (w i))

/-- The Wick count: `E[z_w z̄_{w'}] = #{σ ∈ S_s : w ∘ σ = w'}`. -/
theorem Ec_zs [NeZero d] {s : ℕ} (hN : s < N) (w w' : Cfg d s) :
    Ec N (fun e k => zs (cz N e k) w * star (zs (cz N e k) w'))
      = (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ) := by
  have hN0 : 0 < N := by omega
  have hpt : ∀ e k, zs (cz N e k) w * star (zs (cz N e k) w')
      = ((nr (cz N e k) : ℝ) : ℂ) ^ 0
        * ∏ a, cz N e k a ^ occ w a * star (cz N e k a) ^ occ w' a := by
    intro e k
    rw [pow_zero, one_mul, zs_eq_prod, zs_eq_prod, star_prod, ← Finset.prod_mul_distrib]
    simp_rw [star_pow]
  rw [Ec_congr hpt, Ec_mono hN0 0 _ _ (fun a => by have := cnt_le w a; omega)
    (fun a => by have := cnt_le w' a; omega), card_perm_eq]
  split_ifs with h
  · rw [Mom_zero]; push_cast; rfl
  · simp

/-- The matrix `M_{ww'} = #{σ : w ∘ σ = w'}` acts as `s!` on symmetric vectors. -/
lemma perm_count_sym {s : ℕ} {v : EuclideanSpace ℂ (Cfg d s)} (hv : v ∈ symSub d s) (w : Cfg d s) :
    ∑ w', (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ) * v w'
      = (s.factorial : ℂ) * v w := by
  have h1 : ∀ w', (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ)
      = ∑ σ : Equiv.Perm (Fin s), if w ∘ σ = w' then 1 else 0 := by
    intro w'
    rw [Fintype.card_subtype, Finset.card_filter]; push_cast; rfl
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin s), ∑ w', (if w ∘ σ = w' then (1 : ℂ) else 0) * v w' = v w := by
    intro σ
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hv σ w
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

lemma nice_cohv {s : ℕ} (k : Fin d → Fin N) (a : SymIdx d s) :
    Nice (fun e => cohv (cz N e k) a) := by
  unfold cohv
  simp only [mulVec, dotProduct]
  exact nice_sum _ (fun w _ => (nice_const _).mul (nice_zs k w))

lemma cohv_apply {s : ℕ} (z : Fin d → ℂ) (a : SymIdx d s) :
    cohv z a = ∑ w, star (symJ d s w a) * zs z w := by
  simp [cohv, mulVec, dotProduct, conjTranspose_apply]

/-- eq:coherent: `E[z^s (z^s)^*] = s! · 1` on `Aux`. -/
theorem Ec_cohv [NeZero d] {s : ℕ} (hN : s < N) (a b : SymIdx d s) :
    Ec N (fun e k => cohv (cz N e k) b * star (cohv (cz N e k) a))
      = (s.factorial : ℂ) * (if a = b then 1 else 0) := by
  have hpt : ∀ e k, cohv (cz N e k) b * star (cohv (cz N e k) a)
      = ∑ w, ∑ w', (star (symJ d s w b) * symJ d s w' a)
          * (zs (cz N e k) w * star (zs (cz N e k) w')) := by
    intro e k
    rw [cohv_apply, cohv_apply, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w' _
    rw [star_mul', star_star]; ring
  rw [Ec_congr hpt, Ec_sum _ (fun w _ => fun k =>
    nice_sum _ (fun w' _ => (nice_const _).mul ((nice_zs k w).mul (nice_zs k w').star)))]
  simp_rw [Ec_sum _ (fun w' _ => fun k => (nice_const _).mul ((nice_zs k _).mul (nice_zs k w').star))]
  simp_rw [Ec_const_mul, Ec_zs hN]
  have hcol : ∀ w, ∑ w', (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ) * symJ d s w' a
      = (s.factorial : ℂ) * symJ d s w a :=
    fun w => perm_count_sym (v := (symBasis d s a).val) (symBasis d s a).2 w
  have hJ : ∑ w, star (symJ d s w b) * symJ d s w a = if a = b then 1 else 0 := by
    have := congrFun (congrFun (symJ_conj_mul (d := d) (s := s)) b) a
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    rw [this]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  calc ∑ w, ∑ w', star (symJ d s w b) * symJ d s w' a
          * (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ)
        = ∑ w, star (symJ d s w b) * ∑ w', (Fintype.card {σ : Equiv.Perm (Fin s) // w ∘ σ = w'} : ℂ)
            * symJ d s w' a := by
          apply Finset.sum_congr rfl; intro w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w' _
          ring
    _ = ∑ w, star (symJ d s w b) * ((s.factorial : ℂ) * symJ d s w a) := by
          simp_rw [hcol]
    _ = (s.factorial : ℂ) * (if a = b then 1 else 0) := by
          rw [← hJ, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _
          ring

/-- `K_v^* M K_v`. -/
def kmk {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (v : SymIdx d s → ℂ)
    (M : Matrix (SymIdx d s × β) (SymIdx d s × β) ℂ) : Matrix β β ℂ :=
  (Kz (β := β) v)ᴴ * M * Kz v

/-- eq:coherent in partial-trace form: `s! N_A τ_A(M) = E[(z^s ⊗ ·)^* M (z^s ⊗ ·)]`. -/
theorem ptrA_coh [NeZero d] {s : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (hN : s < N)
    (M : Matrix (SymIdx d s × β) (SymIdx d s × β) ℂ) :
    ((s.factorial * Fintype.card (SymIdx d s) : ℕ) : ℂ) • ptrA M
      = EcM (N := N) (fun e k => kmk (cohv (s := s) (cz N e k)) M) := by
  ext c c'
  have hpt : ∀ e k, (kmk (cohv (s := s) (cz N e k)) M) c c'
      = ∑ a, ∑ a', M (a, c) (a', c') * (cohv (cz N e k) a' * star (cohv (cz N e k) a)) := by
    intro e k
    unfold kmk
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, Kz, Fintype.sum_prod_type]
    simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    ring
  simp only [EcM, of_apply]
  rw [Ec_congr hpt, Ec_sum _ (fun a _ => fun k => nice_sum _ (fun a' _ =>
    (nice_const _).mul ((nice_cohv k a').mul (nice_cohv k a).star)))]
  simp_rw [Ec_sum _ (fun a' _ => fun k => (nice_const _).mul ((nice_cohv k a').mul
    (nice_cohv k _).star)), Ec_const_mul, Ec_cohv hN]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Matrix.smul_apply, smul_eq_mul, ptrA]
  have hA : (Fintype.card (SymIdx d s) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (SymIdx d s) := by
      rw [Fintype.card_fin]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨WithLp.toLp 2 (zs (s := s) (fun _ => (1 : ℂ))), zs_mem _⟩, by
          intro h
          have := congrArg (fun v : symSub d s => (v : EuclideanSpace ℂ (Cfg d s)) (fun _ => 0)) h
          simp [zs] at this⟩
    exact_mod_cast this.ne'
  have hA' : ((Module.finrank ℂ (symSub d s) : ℕ) : ℂ) ≠ 0 := by
    rwa [Fintype.card_fin] at hA
  push_cast
  simp only [Fintype.card_fin]
  field_simp
  simp only [Finset.mul_sum, Finset.sum_mul]

end Kpz.Lax
