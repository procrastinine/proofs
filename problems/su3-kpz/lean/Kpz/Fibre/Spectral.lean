import Kpz.Inputs.Spectral
import Kpz.Setting.CharFun
import Mathlib

/-!
# Consequences of the spectral resolution of a one-parameter unitary group

Stone's theorem together with the spectral theorem in projection-valued-measure form
(Reed–Simon I, Theorems VIII.8 and VIII.6) is `Kpz.Inputs.spectral` (`Kpz/Inputs/Spectral.lean`),
stated for an arbitrary complex Hilbert space `H` with the definitions

* `UGroup V`: `V : ℝ → H →L[ℂ] H` is a strongly continuous one-parameter unitary group
  (`V 0 = 1`, `V (s+t) = V s V t`, `(V t)^* = V (-t)`, `t ↦ V t v` continuous);
* `SpecRes V P`: `P : Set ℝ → H →L[ℂ] H` is a spectral resolution of `V`: for Borel sets,
  `P B` is self-adjoint, `P ℝ = 1`, `P (A ∩ B) = P A P B`, and for every vector `v` there is a
  finite Borel measure `μ` with `μ B = ‖P B v‖²` and `∫ e^{itω} dμ(ω) = ⟨v, V t v⟩`.

Everything else is proved here from these clauses, for an abstract `H`:

* `SpecRes.union`: `P (A ∪ B) = P A + P B` for disjoint Borel sets;
* `SpecRes.comm`: a bounded operator commuting with every `V t` commutes with every `P B`
  (so this is not part of the definition);
* `SpecRes.sm v`, the spectral measure of `v`, with `sm_apply`, `charFun_sm`,
  `sm_eq_of_charFun` (uniqueness), `sm_proj` (`sm (P A v) = (sm v)|_A`);
* `SpecRes.norm_sub_sq`: `‖V t u - u‖² = ∫ (2 - 2cos ωt) dμ_u`;
* `SpecRes.norm_V_sub_proj_le`: `‖(V t - 1) P A v‖ ≤ |t| b ‖P A v‖` for `A ⊆ [-b, b]`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Fibre

/-- `‖x - y‖² = 2‖y‖² - 2 Re⟨y, x⟩` when `‖x‖ = ‖y‖`. -/
lemma norm_sub_sq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ‖x‖ = ‖y‖) : ‖x - y‖ ^ 2 = 2 * ‖y‖ ^ 2 - 2 * (⟪y, x⟫_ℂ).re := by
  rw [@norm_sub_sq ℂ, h, ← inner_conj_symm]
  simp only [RCLike.re_to_complex, Complex.conj_re]
  ring

/-- `‖x + y‖² - ‖x - y‖² = 4 Re⟨x, y⟩`. -/
lemma norm_add_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (⟪x, y⟫_ℂ).re := by
  rw [@norm_add_sq ℂ, @norm_sub_sq ℂ]
  simp only [RCLike.re_to_complex]
  ring

lemma integrable_cexp (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun ω : ℝ => Complex.exp (t * ω * Complex.I)) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun ω => by rw [Complex.norm_exp]; simp)

lemma charFun_add_measure (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  rw [charFun_apply_real, charFun_apply_real, charFun_apply_real,
    integral_add_measure (integrable_cexp μ t) (integrable_cexp ν t)]

end Kpz.Fibre

namespace Kpz.Inputs

open Kpz.Fibre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace UGroup

lemma neg_mul (hV : UGroup V) (t : ℝ) : V (-t) * V t = 1 := by
  rw [← hV.add, neg_add_cancel, hV.zero]

lemma inner_map (hV : UGroup V) (t : ℝ) (a b : H) : ⟪V t a, V t b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hV.adj, ← ContinuousLinearMap.mul_apply,
    hV.neg_mul, ContinuousLinearMap.one_apply]

lemma norm_map (hV : UGroup V) (t : ℝ) (b : H) : ‖V t b‖ = ‖b‖ := by
  have h := hV.inner_map t b b
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖V t b‖ ^ 2 = ‖b‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- The adjoint of an operator commuting with the group commutes with the group. -/
lemma adjoint_comm (hV : UGroup V) {M : H →L[ℂ] H} (hM : ∀ t, M * V t = V t * M) (t : ℝ) :
    ContinuousLinearMap.adjoint M * V t = V t * ContinuousLinearMap.adjoint M := by
  have h := congrArg ContinuousLinearMap.adjoint (hM (-t))
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, hV.adj, neg_neg] at h
  exact h.symm

end UGroup

namespace SpecRes

lemma idem (hS : SpecRes V P) {B : Set ℝ} (hB : MeasurableSet B) : P B * P B = P B := by
  rw [← hS.inter B B hB hB, Set.inter_self]

lemma inner_proj (hS : SpecRes V P) {B : Set ℝ} (hB : MeasurableSet B) (a b : H) :
    ⟪P B a, P B b⟫_ℂ = ⟪a, P B b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hS.adj B hB, ← ContinuousLinearMap.mul_apply,
    hS.idem hB]

lemma inner_proj_left (hS : SpecRes V P) {B : Set ℝ} (hB : MeasurableSet B) (a b : H) :
    ⟪P B a, b⟫_ℂ = ⟪a, P B b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hS.adj B hB]

lemma norm_le (hS : SpecRes V P) {B : Set ℝ} (hB : MeasurableSet B) (v : H) :
    ‖P B v‖ ≤ ‖v‖ := by
  have h1 : ‖P B v‖ ^ 2 = (⟪v, P B v⟫_ℂ).re := by
    rw [← hS.inner_proj hB, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (⟪v, P B v⟫_ℂ).re ≤ ‖v‖ * ‖P B v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [norm_nonneg v, norm_nonneg (P B v)]

/-- The spectral measure of `v`. -/
def sm (hS : SpecRes V P) (v : H) : Measure ℝ := Classical.choose (hS.meas v)

instance isFiniteMeasure_sm (hS : SpecRes V P) (v : H) : IsFiniteMeasure (hS.sm v) :=
  (Classical.choose_spec (hS.meas v)).1

lemma sm_apply (hS : SpecRes V P) (v : H) {B : Set ℝ} (hB : MeasurableSet B) :
    hS.sm v B = ENNReal.ofReal (‖P B v‖ ^ 2) :=
  (Classical.choose_spec (hS.meas v)).2.1 B hB

lemma charFun_sm (hS : SpecRes V P) (v : H) (t : ℝ) : charFun (hS.sm v) t = ⟪v, V t v⟫_ℂ :=
  (Classical.choose_spec (hS.meas v)).2.2 t

lemma sm_real (hS : SpecRes V P) (v : H) {B : Set ℝ} (hB : MeasurableSet B) :
    (hS.sm v).real B = ‖P B v‖ ^ 2 := by
  rw [measureReal_def, hS.sm_apply v hB, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma sm_real_univ (hS : SpecRes V P) (v : H) : (hS.sm v).real Set.univ = ‖v‖ ^ 2 := by
  rw [hS.sm_real v MeasurableSet.univ, hS.univ, ContinuousLinearMap.one_apply]

/-- Uniqueness: a finite measure with Fourier transform `⟨v, V t v⟩` is the spectral measure. -/
theorem sm_eq_of_charFun (hS : SpecRes V P) (v : H) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ t : ℝ, charFun μ t = ⟪v, V t v⟫_ℂ) : μ = hS.sm v :=
  Measure.ext_of_charFun (funext fun t => by rw [h, hS.charFun_sm])

/-- A finite measure with Fourier transform `⟨v, V t v⟩` is `B ↦ ‖P B v‖²`. -/
theorem measure_eq (hS : SpecRes V P) (v : H) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ t : ℝ, charFun μ t = ⟪v, V t v⟫_ℂ) {B : Set ℝ} (hB : MeasurableSet B) :
    μ B = ENNReal.ofReal (‖P B v‖ ^ 2) := by
  rw [hS.sm_eq_of_charFun v μ h, hS.sm_apply v hB]

/-- The spectral measure of `P A v` is the restriction to `A` of that of `v`. -/
theorem sm_proj (hS : SpecRes V P) {A : Set ℝ} (hA : MeasurableSet A) (v : H) :
    hS.sm (P A v) = (hS.sm v).restrict A := by
  refine Measure.ext fun B hB => ?_
  rw [hS.sm_apply _ hB, Measure.restrict_apply hB, hS.sm_apply _ (hB.inter hA),
    hS.inter B A hB hA]
  rfl

/-- Finite additivity of the projections. -/
theorem union (hS : SpecRes V P) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) : P (A ∪ B) = P A + P B := by
  have key : ∀ v : H, ⟪(P (A ∪ B)).toLinearMap v, v⟫_ℂ = ⟪(P A + P B).toLinearMap v, v⟫_ℂ := by
    intro v
    have h1 := measure_union (μ := hS.sm v) hd hB
    rw [hS.sm_apply v (hA.union hB), hS.sm_apply v hA, hS.sm_apply v hB,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h1
    have h2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).1 h1
    have e : ∀ C : Set ℝ, MeasurableSet C → ⟪P C v, v⟫_ℂ = ((‖P C v‖ ^ 2 : ℝ) : ℂ) := by
      intro C hC
      rw [hS.inner_proj_left hC, ← hS.inner_proj hC, inner_self_eq_norm_sq_to_K]
      norm_cast
    show ⟪P (A ∪ B) v, v⟫_ℂ = ⟪(P A + P B) v, v⟫_ℂ
    rw [ContinuousLinearMap.add_apply, inner_add_left, e _ (hA.union hB), e _ hA, e _ hB, h2]
    push_cast; ring
  exact ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 key)

lemma empty (hS : SpecRes V P) : P ∅ = 0 := by
  have h := hS.union MeasurableSet.empty MeasurableSet.empty (disjoint_bot_left)
  rw [Set.union_self] at h
  have h2 : P ∅ + 0 = P ∅ + P ∅ := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- Real parts: `Re⟨M^* v, P B w⟩ = Re⟨v, P B M w⟩` when `M` commutes with the group. -/
lemma comm_re (hS : SpecRes V P) (hV : UGroup V) {M : H →L[ℂ] H}
    (hM : ∀ t, M * V t = V t * M) {B : Set ℝ} (hB : MeasurableSet B) (v w : H) :
    (⟪ContinuousLinearMap.adjoint M v, P B w⟫_ℂ).re = (⟪v, P B (M w)⟫_ℂ).re := by
  have hN := hV.adjoint_comm hM
  obtain ⟨a, ha⟩ : ∃ a, a = ContinuousLinearMap.adjoint M v := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = M w := ⟨_, rfl⟩
  rw [← ha, ← hb']
  -- the two polarized measures
  have hch : ∀ t : ℝ, charFun (hS.sm (a + w) + hS.sm (v - b')) t
      = charFun (hS.sm (v + b') + hS.sm (a - w)) t := by
    intro t
    have i1 : ⟪a, V t w⟫_ℂ = ⟪v, V t b'⟫_ℂ := by
      rw [ha, hb', ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply,
        hM t, ContinuousLinearMap.mul_apply]
    have i2 : ⟪w, V t a⟫_ℂ = ⟪b', V t v⟫_ℂ := by
      rw [ha, hb', ← ContinuousLinearMap.mul_apply, ← hN t, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.adjoint_inner_right]
    rw [charFun_add_measure, charFun_add_measure, hS.charFun_sm, hS.charFun_sm, hS.charFun_sm,
      hS.charFun_sm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]
    linear_combination 2 * i1 + 2 * i2
  have hmeas := Measure.ext_of_charFun (funext hch)
  have h1 := congrArg (fun m : Measure ℝ => m B) hmeas
  simp only [Measure.add_apply] at h1
  rw [hS.sm_apply _ hB, hS.sm_apply _ hB, hS.sm_apply _ hB, hS.sm_apply _ hB,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h1
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h1
  have h3 := norm_add_sq_sub_norm_sub_sq (P B a) (P B w)
  have h4 := norm_add_sq_sub_norm_sub_sq (P B v) (P B b')
  rw [← map_add, ← map_sub, hS.inner_proj hB] at h3 h4
  linarith

/-- **Commutation.** A bounded operator commuting with every `V t` commutes with every
spectral projection `P B`. -/
theorem comm (hS : SpecRes V P) (hV : UGroup V) {M : H →L[ℂ] H}
    (hM : ∀ t, M * V t = V t * M) {B : Set ℝ} (hB : MeasurableSet B) :
    M * P B = P B * M := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  refine Complex.ext (hS.comm_re hV hM hB v w) ?_
  have h := hS.comm_re hV hM hB (Complex.I • v) w
  rw [map_smul, inner_smul_left, inner_smul_left, Complex.conj_I] at h
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero, zero_mul, neg_neg, one_mul, zero_sub, zero_add] at h
  linarith

/-- `‖V t u - u‖² = ∫ (2 - 2 cos ωt) dμ_u(ω)`. -/
theorem norm_sub_sq (hS : SpecRes V P) (hV : UGroup V) (t : ℝ) (u : H) :
    ‖V t u - u‖ ^ 2 = ∫ ω, (2 - 2 * Real.cos (ω * t)) ∂(hS.sm u) := by
  rw [norm_sub_sq_of_norm_eq (hV.norm_map t u), ← hS.charFun_sm, ← Kpz.Setting.integral_cos_eq_re_charFun,
    integral_sub (integrable_const _) ((Kpz.Setting.integrable_cos t).const_mul 2),
    integral_const, integral_const_mul, hS.sm_real_univ, smul_eq_mul]
  ring

/-- **`‖(V t - 1) P A v‖ ≤ |t| b ‖P A v‖`** when `A ⊆ [-b, b]`. -/
theorem norm_V_sub_proj_le (hS : SpecRes V P) (hV : UGroup V) {A : Set ℝ}
    (hA : MeasurableSet A) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ ω ∈ A, |ω| ≤ b) (t : ℝ) (v : H) :
    ‖V t (P A v) - P A v‖ ≤ |t| * b * ‖P A v‖ := by
  have hsq : ‖V t (P A v) - P A v‖ ^ 2 ≤ (|t| * b * ‖P A v‖) ^ 2 := by
    rw [hS.norm_sub_sq hV, hS.sm_proj hA]
    have hle : ∀ᵐ ω ∂((hS.sm v).restrict A), 2 - 2 * Real.cos (ω * t) ≤ (|t| * b) ^ 2 := by
      rw [ae_restrict_iff' hA]
      refine Eventually.of_forall fun ω hω => ?_
      have h1 := Real.one_sub_sq_div_two_le_cos (x := ω * t)
      have h2 : (ω * t) ^ 2 ≤ (|t| * b) ^ 2 := by
        rw [← sq_abs (ω * t), abs_mul, mul_comm]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hb ω hω) (abs_nonneg t)) 2
      linarith
    have hint : Integrable (fun ω : ℝ => 2 - 2 * Real.cos (ω * t)) ((hS.sm v).restrict A) :=
      (integrable_const _).sub ((Kpz.Setting.integrable_cos t).const_mul 2)
    refine (integral_mono_ae hint (integrable_const _) hle).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, hS.sm_real v hA]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The abstract Ward bound** (proof of prop:window): if `T` commutes with the
group, and `e` has the weak derivative `d/dt V t e |_{t=0} = c x`, then
`|c| ‖P[-v,v] (x - T x)‖ ≤ v ‖e - T e‖`. -/
theorem ward (hS : SpecRes V P) (hV : UGroup V) {T : H →L[ℂ] H}
    (hT : ∀ t, T * V t = V t * T) {e x : H} {c : ℂ}
    (hder : ∀ a : H, Tendsto (fun t : ℝ => ⟪a, V t e - e⟫_ℂ / t) (𝓝[≠] 0) (𝓝 (c * ⟪a, x⟫_ℂ)))
    {v : ℝ} (hv : 0 ≤ v) :
    ‖c‖ * ‖P (Set.Icc (-v) v) (x - T x)‖ ≤ v * ‖e - T e‖ := by
  have hI : MeasurableSet (Set.Icc (-v) v) := measurableSet_Icc
  obtain ⟨y, hy⟩ : ∃ y, y = e - T e := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x - T x := ⟨_, rfl⟩
  rw [← hy, ← hz]
  have hVP : ∀ t, V t * P (Set.Icc (-v) v) = P (Set.Icc (-v) v) * V t := fun t =>
    hS.comm hV (fun s => by rw [← hV.add, ← hV.add, add_comm]) hI
  have hF : ∀ a : H, ‖⟪a, P (Set.Icc (-v) v) (c • z)⟫_ℂ‖ ≤ ‖a‖ * (v * ‖y‖) := by
    intro a
    obtain ⟨b, hb⟩ : ∃ b, b = P (Set.Icc (-v) v) a := ⟨_, rfl⟩
    have hlim : Tendsto (fun t : ℝ => ⟪b, V t y - y⟫_ℂ / t) (𝓝[≠] 0)
        (𝓝 ⟪a, P (Set.Icc (-v) v) (c • z)⟫_ℂ) := by
      have h1 := (hder b).sub (hder (ContinuousLinearMap.adjoint T b))
      have e1 : c * ⟪b, x⟫_ℂ - c * ⟪ContinuousLinearMap.adjoint T b, x⟫_ℂ
          = ⟪a, P (Set.Icc (-v) v) (c • z)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, ← hS.inner_proj_left hI, ← hb,
          inner_smul_right, hz, inner_sub_right]
        ring
      rw [e1] at h1
      refine h1.congr fun t => ?_
      have e2 : V t y - y = (V t e - e) - T (V t e - e) := by
        have := congrArg (fun A : H →L[ℂ] H => A e) (hT t)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [hy, map_sub, map_sub, this]; abel
      have e4 : ⟪b, (V t e - e) - T (V t e - e)⟫_ℂ
          = ⟪b, V t e - e⟫_ℂ - ⟪ContinuousLinearMap.adjoint T b, V t e - e⟫_ℂ := by
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_left]
      rw [e2, e4]
      ring
    have hbd : ∀ t : ℝ, t ≠ 0 → ‖⟪b, V t y - y⟫_ℂ / t‖ ≤ ‖a‖ * (v * ‖y‖) := by
      intro t ht
      have e3 : ⟪b, V t y - y⟫_ℂ
          = ⟪a, V t (P (Set.Icc (-v) v) y) - P (Set.Icc (-v) v) y⟫_ℂ := by
        have := congrArg (fun A : H →L[ℂ] H => A y) (hVP t)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [hb, hS.inner_proj_left hI, map_sub, this]
      have h2 := hS.norm_V_sub_proj_le hV hI hv (fun ω hω => abs_le.2 hω) t y
      have h3 := hS.norm_le hI y
      have h4 : ‖V t (P (Set.Icc (-v) v) y) - P (Set.Icc (-v) v) y‖ ≤ |t| * (v * ‖y‖) := by
        refine h2.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hv) (abs_nonneg t)
      rw [e3, norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.2 ht)]
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖a‖ * ‖V t (P (Set.Icc (-v) v) y) - P (Set.Icc (-v) v) y‖
          ≤ ‖a‖ * (|t| * (v * ‖y‖)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = ‖a‖ * (v * ‖y‖) * |t| := by ring
    exact le_of_tendsto hlim.norm (eventually_nhdsWithin_of_forall fun t ht => hbd t ht)
  obtain ⟨a, ha⟩ : ∃ a, a = P (Set.Icc (-v) v) (c • z) := ⟨_, rfl⟩
  have h6 : ‖a‖ ^ 2 ≤ ‖a‖ * (v * ‖y‖) := by
    have h5 := hF a
    rw [← ha] at h5
    have e5 : ‖⟪a, a⟫_ℂ‖ = ‖a‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
    rwa [e5] at h5
  have h7 : ‖a‖ ≤ v * ‖y‖ := by
    by_contra hcon
    rw [not_le] at hcon
    have h8 : 0 ≤ v * ‖y‖ := by positivity
    nlinarith [norm_nonneg a]
  rwa [ha, map_smul, norm_smul] at h7

end SpecRes

end Kpz.Inputs

namespace Kpz.Fibre

/-- Weak convergence follows from boundedness and convergence against a dense set. -/
lemma tendsto_inner_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {l : Filter ι} {w : ι → E} {z : E} {C : ℝ} (hC : ∀ᶠ i in l, ‖w i‖ ≤ C)
    {D : Set E} (hD : Dense D) (h : ∀ a ∈ D, Tendsto (fun i => ⟪a, w i⟫_ℂ) l (𝓝 ⟪a, z⟫_ℂ))
    (a : E) : Tendsto (fun i => ⟪a, w i⟫_ℂ) l (𝓝 ⟪a, z⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C 0 + ‖z‖ + 1 := ⟨_, rfl⟩
  have hC'pos : 0 < C' := by
    rw [hC']; have := le_max_right C 0; have := norm_nonneg z; linarith
  obtain ⟨a', ha', ha'D⟩ := Metric.dense_iff.1 hD a (ε / (3 * C')) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at ha'
  have h1 := (Metric.tendsto_nhds.1 (h a' ha'D)) (ε / 3) (by positivity)
  filter_upwards [h1, hC] with i hi hCi
  rw [dist_eq_norm] at hi ⊢
  have e : ⟪a, w i⟫_ℂ - ⟪a, z⟫_ℂ
      = ⟪a - a', w i⟫_ℂ + (⟪a', w i⟫_ℂ - ⟪a', z⟫_ℂ) - ⟪a - a', z⟫_ℂ := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [e]
  have h2 : ‖⟪a - a', w i⟫_ℂ‖ ≤ ‖a - a'‖ * max C 0 :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hCi.trans (le_max_left _ _)) (norm_nonneg _))
  have h3 : ‖⟪a - a', z⟫_ℂ‖ ≤ ‖a - a'‖ * ‖z‖ := norm_inner_le_norm _ _
  have h4 : ‖a - a'‖ * C' < ε / 3 := by
    have := mul_lt_mul_of_pos_right ha' hC'pos
    refine this.trans_le (le_of_eq ?_)
    field_simp
  have h5 : ‖a - a'‖ * max C 0 + ‖a - a'‖ * ‖z‖ ≤ ‖a - a'‖ * C' := by
    rw [hC']; nlinarith [norm_nonneg (a - a')]
  calc ‖⟪a - a', w i⟫_ℂ + (⟪a', w i⟫_ℂ - ⟪a', z⟫_ℂ) - ⟪a - a', z⟫_ℂ‖
      ≤ ‖⟪a - a', w i⟫_ℂ‖ + ‖⟪a', w i⟫_ℂ - ⟪a', z⟫_ℂ‖ + ‖⟪a - a', z⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

end Kpz.Fibre
