import Kpz.ThermalPressure.StripSource
import Kpz.ThermalState.FusionMass

/-!
# Differentiation and pairing of the strip convolution
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet
variable {f g k f' g' k' : ℝ → ℝ}

/-- A centre line obtained from the sum of two boundary values and a signed
contact term. The integral is required to exist at every real argument. -/
structure Reproduces (f g k : ℝ → ℝ) : Prop where
  integrable : ∀ x, Integrable (fun y => strip (x-y) * g y)
  formula : ∀ x, f x = extend g x + k x

namespace Reproduces

lemma add (h : Reproduces f g k) (h' : Reproduces f' g' k') :
    Reproduces (f+f') (g+g') (k+k') := by
  constructor
  · intro x
    simp only [Pi.add_apply,mul_add]
    exact (h.integrable x).add (h'.integrable x)
  · intro x
    simp only [Pi.add_apply,h.formula,h'.formula,Jet.extend,mul_add]
    rw [integral_add (h.integrable x) (h'.integrable x)]
    abel

lemma smul (h : Reproduces f g k) (a : ℝ) :
    Reproduces (a • f) (a • g) (a • k) := by
  constructor
  · intro x
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (strip _)]
    exact (h.integrable x).const_mul _
  · intro x
    simp only [Pi.smul_apply,smul_eq_mul,h.formula,Jet.extend,mul_left_comm (strip _),
      integral_const_mul,mul_add]

lemma zero : Reproduces 0 0 0 := by
  constructor <;> simp [Jet.extend]

lemma sum {ι : Type*} (s : Finset ι) (f g k : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Reproduces (f i) (g i) (k i)) :
    Reproduces (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A derivative can be moved onto the boundary data because the kernel is
translation invariant. The derivative bound is only needed on the real axis. -/
lemma differentiate (h : Reproduces f g k)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hk : ∀ x, HasDerivAt k (k' x) x)
    (hg' : Continuous g') {A : ℝ} (ha : ∀ x, |g' x| ≤ A) :
    Reproduces f' g' k' := by
  have hi (x : ℝ) : Integrable (fun y => strip y * g (x-y)) := by
    have hs := (integrable_comp_sub_left (fun y => strip (x-y) * g y) x).mpr (h.integrable x)
    simpa [Function.comp_def] using hs
  refine ⟨extend_integrand hg'.measurable ha,fun x => ?_⟩
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (𝕜:=ℝ) (x₀:=x) (s:=Set.univ)
    (F:=fun z y => strip y * g (z-y)) (F':=fun z y => strip y * g' (z-y))
    (bound:=fun y => strip y * A)
    univ_mem (.of_forall fun z => (hi z).aestronglyMeasurable) (hi x)
    ((strip_measurable.mul (hg'.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (.of_forall fun y z _ => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (strip_pos _)]
      exact mul_le_mul_of_nonneg_left (ha _) (strip_pos _).le)
    (strip_integrable.mul_const A) (.of_forall fun y z _ => by
      have hd := ((hg (z-y)).comp z ((hasDerivAt_id' z).sub_const y)).const_mul (strip y)
      simpa only [Function.comp_def,mul_one] using hd)
  have hd : HasDerivAt (extend g) (extend g' x) x := by
    rw [funext (Cauchy.shifted g),Cauchy.shifted]
    exact he.2
  have h₀ : f = extend g + k := funext h.formula
  exact (hf x).unique (by rw [h₀]; exact hd.add (hk x))

lemma mass (h : Reproduces f g k) (hg : Integrable g) (hk : Integrable k) :
    ∫ x, f x = (∫ x, g x)/2 + ∫ x, k x := by
  simp_rw [h.formula]
  rw [integral_add (extend_integrable hg) hk,integral_extend hg]

lemma test (h : Reproduces f g k) (hg : Integrable g) (hk : Integrable k)
    {w : ℝ → ℝ} {A : ℝ} (hw : Measurable w) (ha : ∀ x, |w x| ≤ A) :
    (∫ x, f x * w x) = (∫ y, g y * extend w y) + ∫ x, k x * w x := by
  have hi {a : ℝ → ℝ} (h : Integrable a) : Integrable (fun x => a x * w x) :=
    integrable_weighted_at h (g:=fun _ : Unit => w) (fun _ => hw) (fun _ => ha) ()
  simp_rw [h.formula,add_mul]
  rw [integral_add (hi (extend_integrable hg)) (hi hk),pairing hg hw ha]

end Reproduces

end Kpz.ThermalPressure
