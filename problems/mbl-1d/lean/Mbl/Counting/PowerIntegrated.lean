module

public import Mbl.Counting.PowerComparison
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Averaging the two-cut comparison

The measure used for averaging the twist angle can be arbitrary.
Averaging the pointwise lower bound avoids any sign assumption on the
measured trace. Each pair of mean-square costs separates by Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {K Ω : Type*} [Fintype K] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma cauchy {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ ∧
    (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have h {u : Ω → ℝ} (hi : Integrable u μ) (hu : ∀ x, 0 ≤ u x) :
      MemLp (fun x => Real.sqrt (u x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)]
    simpa only [Real.sq_sqrt (hu _)] using hi
  refine ⟨(h hf hf').integrable_mul (h hg hg'),?_⟩
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => Real.sqrt (f x)) (g := fun x => Real.sqrt (g x))
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact h hf hf')
    (by rw [ENNReal.ofReal_ofNat]; exact h hg hg')
  simp only [Real.rpow_two,Real.sq_sqrt (hf' _),Real.sq_sqrt (hg' _),
    ← Real.sqrt_eq_rpow] at ht
  exact ht

private lemma combine {f a b c d e z : Ω → ℝ} (S R : ℝ)
    (h : ∀ x, S*f x ≤ z x + Real.sqrt (a x) * Real.sqrt (b x) +
      Real.sqrt (c x) * Real.sqrt (d x) + 2 * (Real.sqrt (e x) * Real.sqrt (b x)) +
      R * (Real.sqrt (f x) * Real.sqrt (b x)))
    (hr : 0 ≤ R) (hf : Integrable f μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) (he : Integrable e μ) (hz : Integrable z μ)
    (hf' : ∀ x, 0 ≤ f x) (ha' : ∀ x, 0 ≤ a x) (hb' : ∀ x, 0 ≤ b x)
    (hc' : ∀ x, 0 ≤ c x) (hd' : ∀ x, 0 ≤ d x) (he' : ∀ x, 0 ≤ e x) :
    S*(∫ x, f x ∂μ) ≤ (∫ x, z x ∂μ) +
      Real.sqrt (∫ x, a x ∂μ) * Real.sqrt (∫ x, b x ∂μ) +
      Real.sqrt (∫ x, c x ∂μ) * Real.sqrt (∫ x, d x ∂μ) +
      2 * (Real.sqrt (∫ x, e x ∂μ) * Real.sqrt (∫ x, b x ∂μ)) +
      R * (Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, b x ∂μ)) := by
  obtain ⟨h1,k1⟩ := cauchy ha hb ha' hb'
  obtain ⟨h2,k2⟩ := cauchy hc hd hc' hd'
  obtain ⟨h3,k3⟩ := cauchy he hb he' hb'
  obtain ⟨h4,k4⟩ := cauchy hf hb hf' hb'
  have h12 := (hz.add h1).add h2
  have h123 := h12.add (h3.const_mul 2)
  have m := integral_mono (hf.const_mul S) (h123.add (h4.const_mul R)) h
  rw [integral_const_mul,integral_add' h123 (h4.const_mul R),
    integral_add' h12 (h3.const_mul 2),integral_add' (hz.add h1) h2,
    integral_add' hz h1,integral_const_mul,integral_const_mul] at m
  exact m.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl k1) k2)
    (mul_le_mul_of_nonneg_left k3 (by norm_num))) (mul_le_mul_of_nonneg_left k4 hr))

/-- The weighted tracial norm of a family of finite matrices. -/
def weighted (μ : Measure Ω) (F : Ω → Matrix K K ℂ) :=
    Real.sqrt (∫ a, hsSq (F a) ∂μ)

variable [DecidableEq K]

/-- Data of a remote phase test. The families F and G can be measured
at two neighboring angles using the same probability space. -/
structure Test (K : Type*) [Fintype K] [DecidableEq K]
    (Ω : Type*) [MeasurableSpace Ω] where
  U : Matrix K K ℂ
  M : Matrix K K ℂ
  L : Matrix K K ℂ
  J : Matrix K K ℂ
  F : Ω → Matrix K K ℂ
  G : Ω → Matrix K K ℂ
  h : ℝ
  unitary_U : U ∈ unitary (Matrix K K ℂ)
  hermitian_M : M.IsHermitian
  hermitian_L : L.IsHermitian
  hermitian_J : J.IsHermitian

namespace Test

variable (T : Test K Ω)

def remainder := T.h^2 * taylorCost T.M T.L

def main := signal T.U T.M T.L T.J T.h

def timeF (a : Ω) := coords T.U (T.F a) - T.F a

def timeG (a : Ω) := coords T.U (T.G a) - T.G a

def angle (a : Ω) := T.G a - propagator T.L (-T.h)*T.F a

def current (a : Ω) := T.J*T.F a

def shifted (a : Ω) := T.J*propagator T.M T.h*coords T.U (T.G a)

def spatial (a : Ω) := spatialCost T.U (propagator T.M T.h)
    (propagator T.L (-T.h)) (T.F a) (T.G a) T.J

/-- Square-integrability of the six families used in the comparison
and integrability of the spatial error. -/
structure Finite (μ : Measure Ω) : Prop where
  short : Integrable (fun a => hsSq (T.F a)) μ
  timeF : Integrable (fun a => hsSq (T.timeF a)) μ
  timeG : Integrable (fun a => hsSq (T.timeG a)) μ
  angle : Integrable (fun a => hsSq (T.angle a)) μ
  current : Integrable (fun a => hsSq (T.current a)) μ
  shifted : Integrable (fun a => hsSq (T.shifted a)) μ
  spatial : Integrable T.spatial μ

/-- A single weighted inequality, before inserting any spatial,
temporal or angular regularity bounds. -/
theorem integrated [Nonempty K] (hi : T.Finite μ) :
    T.main * (∫ a, hsSq (T.F a) ∂μ) ≤
      (∫ a, T.spatial a ∂μ) + weighted μ T.timeG * weighted μ T.current +
      weighted μ T.timeF * weighted μ T.shifted +
      2 * (weighted μ T.angle * weighted μ T.current) +
      T.remainder * (weighted μ T.F * weighted μ T.current) := by
  refine combine T.main T.remainder ?_ ?_ hi.short hi.timeG hi.current hi.timeF
    hi.shifted hi.angle hi.spatial (fun _ => hsSq_nonneg _) (fun _ => hsSq_nonneg _)
    (fun _ => hsSq_nonneg _) (fun _ => hsSq_nonneg _) (fun _ => hsSq_nonneg _)
    (fun _ => hsSq_nonneg _)
  · exact fun a => comparison T.unitary_U T.hermitian_M T.hermitian_L T.hermitian_J
      T.h (T.F a) (T.G a)
  · unfold remainder taylorCost
    positivity

end Test

end Mbl.Counting.Power
