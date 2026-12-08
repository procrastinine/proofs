import Kpz.Mixture.MixtureD
import Kpz.Mixture.UniformScale

/-!
# The `SU(d)` mixture structure as an identity in law

thm:mixture, the form "equivalently, … in law" and part (i).  With `U_r` uniform on `[-r, r]`
(`unifLaw r`, `U_0 = 0`) and all uniform variables independent of each other and of `J`,

`J + Σ_{i<j} U_{(j-i)/2}  =(law)  Σ_{i<j} U_{(λ_i - λ_j + j - i)/2}`

for a random label `λ` with law `(w_λ)` (`mixture_law`); for `d = 3`,
`J + U_{1/2} + U'_{1/2} + U_1 =(law) U_{(a+1)/2} + U_{(b+1)/2} + U_{(a+b+2)/2}` with `a ≡ b (mod 3)`
(`mixture_law_three`).  Both follow from eq:mixture (`Kpz.Mixture.mixture_identity`,
`Kpz.Mixture.mixture_identity_three`), because the characteristic function of `U_r` is
`sinc(r θ)` and finite measures on the line are determined by their characteristic functions.

The law of a sum of independent variables is the convolution of their laws, and the law of the
sum given a random label is the mixture `Σ_λ w_λ · law(Σ_{i<j} U_{(λ_i - λ_j + j - i)/2})`.
-/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal Matrix
namespace Kpz.Mixture
open Kpz.Lax Kpz.Experiment

variable {d L : ℕ}

/-- The uniform law `U_r` on `[-r, r]` (`U_0 = 0`). -/
def unifLaw (r : ℝ) : Measure ℝ := unifOne.map (r * ·)

instance (r : ℝ) : IsProbabilityMeasure (unifLaw r) :=
  inferInstanceAs (IsProbabilityMeasure (unifOne.map (r * ·)))

lemma charFun_unifLaw (r θ : ℝ) : charFun (unifLaw r) θ = (Real.sinc (r * θ) : ℂ) := by
  rw [unifLaw, charFun_map_mul, charFun_unifOne]

/-- The law of `U_{r_1} + … + U_{r_k}`, independent uniform variables. -/
def unifSumLaw : List ℝ → Measure ℝ
  | [] => Measure.dirac 0
  | r :: rs => unifLaw r ∗ unifSumLaw rs

instance isProbabilityMeasure_unifSumLaw : ∀ rs : List ℝ, IsProbabilityMeasure (unifSumLaw rs)
  | [] => by
    rw [unifSumLaw]
    infer_instance
  | r :: rs => by
    have := isProbabilityMeasure_unifSumLaw rs
    rw [unifSumLaw]
    infer_instance

lemma charFun_unifSumLaw : ∀ (rs : List ℝ) (θ : ℝ),
    charFun (unifSumLaw rs) θ = ((rs.map fun r => Real.sinc (r * θ)).prod : ℝ)
  | [], θ => by simp [unifSumLaw]
  | r :: rs, θ => by
    rw [unifSumLaw, charFun_conv, charFun_unifLaw, charFun_unifSumLaw rs θ, List.map_cons,
      List.prod_cons]
    push_cast
    ring

/-- The half-widths `(λ_i - λ_j + j - i)/2` of the pairs `i < j`. -/
def pairWidths (lam : Fin d → ℕ) : List ℝ :=
  (univ.sigma fun i : Fin d => Ioi i).toList.map fun p => halfWidth lam p.1 p.2

/-- The law of `Σ_{i<j} U_{(λ_i - λ_j + j - i)/2}`, independent uniform variables. -/
def pairUnifLaw (lam : Fin d → ℕ) : Measure ℝ := unifSumLaw (pairWidths lam)

instance (lam : Fin d → ℕ) : IsProbabilityMeasure (pairUnifLaw lam) :=
  isProbabilityMeasure_unifSumLaw _

/-- The characteristic function of `Σ_{i<j} U_{(λ_i - λ_j + j - i)/2}` is
`Π_{i<j} sinc((λ_i - λ_j + j - i)θ/2)`. -/
lemma charFun_pairUnifLaw (lam : Fin d → ℕ) (θ : ℝ) :
    charFun (pairUnifLaw lam) θ = (sincProd lam θ : ℂ) := by
  rw [pairUnifLaw, charFun_unifSumLaw, pairWidths, List.map_map, Finset.prod_map_toList,
    Finset.prod_sigma]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
  simp only [Function.comp_apply]
  rw [mul_comm]

/-- **Characteristic functions to laws.**  If `φ_μ φ_ν = Σ_i w_i φ_{ν_i}` with `w_i ≥ 0`, then
`μ ∗ ν = Σ_i w_i ν_i`. -/
lemma conv_eq_mixture {ι : Type*} (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ν' : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν' i)]
    (h : ∀ θ, charFun μ θ * charFun ν θ = ∑ i ∈ S, (w i : ℂ) * charFun (ν' i) θ) :
    μ ∗ ν = ∑ i ∈ S, ENNReal.ofReal (w i) • ν' i := by
  have hfin : ∀ i, IsFiniteMeasure (ENNReal.ofReal (w i) • ν' i) := fun i =>
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hint : ∀ (θ : ℝ) (i : ι),
      Integrable (fun x : ℝ => Complex.exp (θ * x * Complex.I)) (ν' i) := fun θ i =>
    (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  rw [charFun_conv, h θ, charFun_apply_real,
    integral_finsetSum_measure fun i _ => (hint θ i).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), Complex.real_smul, charFun_apply_real]

/-- **thm:mixture, identity in law**, for every `d`.  With the labels and weights of
`Kpz.Mixture.mixture_identity`, `J + Σ_{i<j} U_{(j-i)/2}` has the law of
`Σ_{i<j} U_{(λ_i - λ_j + j - i)/2}` for a random label `λ` of law `(w_λ)`, the uniform variables
being independent of each other and of `J`, and conditionally independent given `λ`. -/
theorem mixture_law [NeZero d] {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hWu : Wᴴ * W = 1)
    (hW : SUInvariant W) (A : Finset (Fin L)) :
    ∃ (S : Finset (Fin d → ℕ)) (w : (Fin d → ℕ) → ℝ),
      (∀ lam ∈ S, IsLabel lam ∧ d ∣ ∑ i, lam i) ∧ (∀ lam, 0 ≤ w lam) ∧ (∀ lam ∉ S, w lam = 0) ∧
      ∑ lam ∈ S, w lam = 1 ∧
      twoLaw W (prinZ A) ∗ pairUnifLaw (0 : Fin d → ℕ) =
        ∑ lam ∈ S, ENNReal.ofReal (w lam) • pairUnifLaw lam := by
  obtain ⟨S, w, hS, hw, hw0, hsum, hid⟩ := mixture_identity hWu hW A
  have := twoLaw_prob hWu (prinZ A)
  refine ⟨S, w, hS, hw, hw0, hsum, conv_eq_mixture _ _ S w hw _ fun θ => ?_⟩
  simp only [charFun_pairUnifLaw]
  exact hid θ

/-- **thm:mixture (i), identity in law.**  For `d = 3` and `q = diag(1, 0, -1)` there are finitely
many pairs `(a, b)` with `a ≡ b (mod 3)` and weights `w_{ab} ≥ 0`, `Σ w_{ab} = 1`, such that
`J + U_{1/2} + U'_{1/2} + U_1 =(law) U_{(a+1)/2} + U_{(b+1)/2} + U_{(a+b+2)/2}` for a random
`(a, b)` of law `(w_{ab})`, all uniform variables independent (conditionally on `(a, b)` on the
right). -/
theorem mixture_law_three {W : Matrix (Cfg 3 L) (Cfg 3 L) ℂ} (hWu : Wᴴ * W = 1)
    (hW : SUInvariant W) (A : Finset (Fin L)) :
    ∃ (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ),
      (∀ ab ∈ S, ab.1 % 3 = ab.2 % 3) ∧ (∀ ab, 0 ≤ w ab) ∧ (∀ ab ∉ S, w ab = 0) ∧
      ∑ ab ∈ S, w ab = 1 ∧
      twoLaw W (prinZ A) ∗ (unifLaw (1 / 2) ∗ unifLaw (1 / 2) ∗ unifLaw 1) =
        ∑ ab ∈ S, ENNReal.ofReal (w ab) • (unifLaw (((ab.1 : ℝ) + 1) / 2) ∗
          unifLaw (((ab.2 : ℝ) + 1) / 2) ∗ unifLaw (((ab.1 : ℝ) + ab.2 + 2) / 2)) := by
  obtain ⟨S, w, hS, hw, hw0, hsum, hid⟩ := mixture_identity_three hWu hW A
  have := twoLaw_prob hWu (prinZ A)
  refine ⟨S, w, hS, hw, hw0, hsum, conv_eq_mixture _ _ S w hw _ fun θ => ?_⟩
  simp only [charFun_conv, charFun_unifLaw, div_mul_eq_mul_div, one_mul]
  have h := hid θ
  push_cast at h
  simpa only [mul_assoc] using h

end Kpz.Mixture
