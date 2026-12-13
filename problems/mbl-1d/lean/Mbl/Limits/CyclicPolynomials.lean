module

public import Mbl.Limits.Frequency

/-!
# Spectral polynomials on one orbit

The scalar correlation of a vector determines all Gram matrices of its
time translates. Thus any finite linear combination of those vectors
can be paired with a trigonometric polynomial having exactly the same
squared norm in the scalar frequency law. This construction does not
need a spectral theorem for the generator.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
open BoundedContinuousFunction

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orbit vectors paired with their trigonometric polynomials. The relation
allows distinct polynomials agreeing almost everywhere in the frequency law. -/
def polynomials (D : Dynamics E) (x : E) : Submodule ℂ (E × (ℝ →ᵇ ℂ)) :=
  Submodule.span ℂ (Set.range fun t => (D.U t x, innerProbChar t))

/-- Algebraic cyclic subspace of an orbit. -/
def cyclic (D : Dynamics E) (x : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun t => D.U t x)

variable {D : Dynamics E} {x y : E} {ν : ProbabilityMeasure ℝ}

lemma translate_mem (D : Dynamics E) (x : E) (t : ℝ) :
    (D.U t x, innerProbChar t) ∈ D.polynomials x :=
  Submodule.subset_span ⟨t, rfl⟩

lemma zero_mem_polynomials (D : Dynamics E) (x : E) : (x, 1) ∈ D.polynomials x := by
  simpa only [D.zero, innerProbChar_zero] using D.translate_mem x 0

lemma polynomial_of_mem (hy : y ∈ D.cyclic x) :
    ∃ f : ℝ →ᵇ ℂ, (y,f) ∈ D.polynomials x := by
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨t, rfl⟩ := hz
    exact ⟨_, D.translate_mem x t⟩
  | zero => exact ⟨0, (D.polynomials x).zero_mem⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p+q, (D.polynomials x).add_mem hp hq⟩
  | smul c _ _ hp =>
    obtain ⟨p, hp⟩ := hp
    exact ⟨c • p, (D.polynomials x).smul_mem c hp⟩

lemma char_add (s t : ℝ) : innerProbChar (s+t) = innerProbChar s * innerProbChar t := by
  ext ω
  simp only [innerProbChar_apply, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_apply]

lemma polynomial_translate {p : E × (ℝ →ᵇ ℂ)} (hp : p ∈ D.polynomials x) (s : ℝ) :
    (D.U s p.1, innerProbChar s * p.2) ∈ D.polynomials x := by
  induction hp using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨t, rfl⟩ := hz
    simpa only [D.add, char_add] using D.translate_mem x (s+t)
  | zero =>
    simp
    exact (D.polynomials x).zero_mem
  | add _ _ _ _ hp hq =>
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    exact (D.polynomials x).add_mem hp hq
  | smul c _ _ hp =>
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm]
    exact (D.polynomials x).smul_mem c hp

lemma char_sub (s t ω : ℝ) :
    innerProbChar (t-s) ω = conj (innerProbChar s ω) * innerProbChar t ω := by
  rw [innerProbChar_apply, innerProbChar_apply, innerProbChar_apply,
    inner_sub_right, Complex.ofReal_sub, sub_mul, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add, sub_eq_neg_add]

lemma orbit_inner (D : Dynamics E) (x : E) (s t : ℝ) :
    ⟪D.U s x, D.U t x⟫_ℂ = ⟪x, D.U (t-s) x⟫_ℂ := by
  have he := (D.U s).inner_map_map x (D.U (t-s) x)
  rwa [← D.add, add_sub_cancel] at he

lemma product_integrable (ν : ProbabilityMeasure ℝ) (f g : ℝ →ᵇ ℂ) :
    Integrable (fun ω => conj (f ω) * g ω) (ν : Measure ℝ) :=
  (star f * g).integrable _

/-- A polynomial with its Hilbert-space vector has the same inner product
against each generator. -/
theorem HasLaw.polynomial_test (h : D.HasLaw x ν) (s : ℝ)
    {q : E × (ℝ →ᵇ ℂ)} (hq : q ∈ D.polynomials x) :
    ⟪D.U s x, q.1⟫_ℂ = ∫ ω, conj (innerProbChar s ω) * q.2 ω ∂(ν : Measure ℝ) := by
  induction hq using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨t, rfl⟩ := hz
    simp only [D.orbit_inner, h _, charFun_eq_integral_innerProbChar, char_sub]
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hp, hq,
      add_apply, mul_add]
    rw [integral_add (product_integrable _ _ _) (product_integrable _ _ _)]
  | smul c p _ hp =>
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hp,
      smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- Exact scalar spectral representation on the algebraic cyclic subspace. -/
theorem HasLaw.polynomial_inner (h : D.HasLaw x ν) {p q : E × (ℝ →ᵇ ℂ)}
    (hp : p ∈ D.polynomials x) (hq : q ∈ D.polynomials x) :
    ⟪p.1, q.1⟫_ℂ = ∫ ω, conj (p.2 ω) * q.2 ω ∂(ν : Measure ℝ) := by
  induction hp using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨s, rfl⟩ := hz
    exact h.polynomial_test s hq
  | zero => simp
  | add p r _ _ hp hr =>
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hp, hr,
      add_apply, map_add, add_mul]
    rw [integral_add (product_integrable _ _ _) (product_integrable _ _ _)]
  | smul c p _ hp =>
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hp,
      smul_apply, smul_eq_mul, map_mul, mul_assoc, integral_const_mul]

/-- Parseval identity on finite orbit sums. -/
theorem HasLaw.polynomial_norm (h : D.HasLaw x ν) {f : ℝ →ᵇ ℂ}
    (hp : (y,f) ∈ D.polynomials x) :
    ∫ ω, ‖f ω‖ ^ 2 ∂(ν : Measure ℝ) = ‖y‖ ^ 2 := by
  have he := h.polynomial_inner hp hp
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  simpa only [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] using! he.symm

end Dynamics

end Mbl.Limits
