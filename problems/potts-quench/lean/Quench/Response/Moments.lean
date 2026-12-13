module

public import Quench.Response.Cone
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniqueness from two bounded coordinates

A finite measure is determined by the mixed moments of any pair of bounded continuous
real functions that jointly separate points. For spectra of infinite mass we first
multiply by a strictly positive integrable weight. The coordinates need not be proper.
-/

public section
noncomputable section

open Filter Set MeasureTheory Topology BoundedContinuousFunction
open scoped ENNReal

namespace Quench

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- Mixed moments suffice even when the coordinate image is not closed.
The multipliers preserving moment agreement form a point-separating algebra. -/
theorem moments_ext {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F G : X →ᵇ ℝ) (sep : ∀ x y, F x = F y → G x = G y → x = y)
    (hm : ∀ m n : ℕ, ∫ x, F x ^ m * G x ^ n ∂μ = ∫ x, F x ^ m * G x ^ n ∂ν) : μ = ν := by
  let P (h : X →ᵇ ℝ) := ∀ m n : ℕ, ∫ x, (h * F ^ m * G ^ n) x ∂μ =
    ∫ x, (h * F ^ m * G ^ n) x ∂ν
  have h1 : P 1 := fun m n => by simpa [mul_apply, pow_apply] using hm m n
  let A : StarSubalgebra ℝ (X →ᵇ ℝ) :=
    { carrier := {f | ∀ h, P h → P (f * h)}
      mul_mem' := by
        intro a b ha hb h hh
        rw [mul_assoc]
        exact ha _ (hb h hh)
      add_mem' := by
        intro a b ha hb h hh m n
        simp only [add_mul, add_apply]
        rw [integral_add (integrable μ (a * h * F ^ m * G ^ n))
            (integrable μ (b * h * F ^ m * G ^ n)),
          integral_add (integrable ν (a * h * F ^ m * G ^ n))
            (integrable ν (b * h * F ^ m * G ^ n)),
          ha h hh m n, hb h hh m n]
      algebraMap_mem' := by
        intro r h hh m n
        rw [mul_assoc _ h, mul_assoc _ (h * F ^ m)]
        simp only [mul_apply (algebraMap ℝ (X →ᵇ ℝ) r), BoundedContinuousFunction.algebraMap_apply, smul_eq_mul,
          mul_one, integral_const_mul, hh m n]
      star_mem' := by
        intro a ha
        have he : star a = a := BoundedContinuousFunction.ext fun x => by
          rw [star_apply, star_trivial]
        rwa [he] }
  have hF : F ∈ A := by
    intro h hh m n
    rw [show F * h * F ^ m * G ^ n = h * F ^ (m + 1) * G ^ n by ring]
    exact hh (m + 1) n
  have hG : G ∈ A := by
    intro h hh m n
    rw [show G * h * F ^ m * G ^ n = h * F ^ m * G ^ (n + 1) by ring]
    exact hh m (n + 1)
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A)
  · intro x y hxy
    by_cases h : F x = F y
    · exact ⟨G, ⟨_, StarSubalgebra.mem_map.mpr ⟨G, hG, rfl⟩, rfl⟩, fun e => hxy (sep x y h e)⟩
    · exact ⟨F, ⟨_, StarSubalgebra.mem_map.mpr ⟨F, hF, rfl⟩, rfl⟩, h⟩
  · intro g hg
    have hp : P (g * 1) := hg 1 h1
    simpa using hp 0 0

/-- A strictly positive integrable tilt allows infinite total mass. -/
theorem weighted_moments_ext {μ ν : Measure X} {w : X → ℝ}
    (hw : Measurable w) (hp : ∀ x, 0 < w x) (hi : Integrable w μ) (hj : Integrable w ν)
    (F G : X →ᵇ ℝ) (sep : ∀ x y, F x = F y → G x = G y → x = y)
    (hm : ∀ m n : ℕ, ∫ x, w x * (F x ^ m * G x ^ n) ∂μ =
      ∫ x, w x * (F x ^ m * G x ^ n) ∂ν) : μ = ν := by
  let W := fun x => ENNReal.ofReal (w x)
  have hW : Measurable W := hw.ennreal_ofReal
  have hW0 : ∀ x, W x ≠ 0 := fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'
  have hWf : ∀ x, W x < ∞ := fun _ => ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.withDensity W) := isFiniteMeasure_withDensity hi.lintegral_lt_top.ne
  have : IsFiniteMeasure (ν.withDensity W) := isFiniteMeasure_withDensity hj.lintegral_lt_top.ne
  have eq : μ.withDensity W = ν.withDensity W := by
    apply moments_ext F G sep
    intro m n
    rw [integral_withDensity_eq_integral_toReal_smul hW (ae_of_all μ hWf),
      integral_withDensity_eq_integral_toReal_smul hW (ae_of_all ν hWf)]
    simpa only [W, smul_eq_mul, ENNReal.toReal_ofReal (hp _).le] using hm m n
  simpa only [withDensity_inv_same hW (ae_of_all _ hW0)
    (ae_of_all _ (fun x => (hWf x).ne))] using
      congrArg (fun ρ : Measure X => ρ.withDensity (fun x => (W x)⁻¹)) eq

/-- Turn a continuous test with values in the unit interval into a bounded one. -/
@[expose] def unitTest (f : X → ℝ) (hc : Continuous f) (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) : X →ᵇ ℝ :=
  mkOfBound ⟨f, hc⟩ 1 fun x y => by
    change dist (f x) (f y) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(h x).1, (h x).2, (h y).1, (h y).2]

omit [MeasurableSpace X] [PolishSpace X] [BorelSpace X] in
@[simp] theorem unitTest_apply (f : X → ℝ) (hc : Continuous f)
    (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : X) : unitTest f hc h x = f x := rfl

end Quench
end
