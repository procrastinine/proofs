import Kpz.Noise.Frequency
import Kpz.Noise.Main
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The rescaled frequency law tends to the Cauchy law (thm:noise-diffusion (i)):
proof of `Kpz.Noise.NoiseCauchyLimit`.

By lem:noise-pd (`Kpz.Noise.noisePD`), `𝒟κ² ⟨e_k, (s𝒟κ² - 𝓛)⁻¹ e_k⟩ = ∫ s / (s² + y²) dν(y)` for
the law `ν` of `ω / (𝒟κ²)` under the frequency law `μ_{L,k}`, and by `Kpz.Noise.noiseDiffusionLimit`
this tends to `1 / (1 + s)`, the value of the same integral for the Cauchy law, uniformly in `L`
and `s`. The manuscript concludes (proof of thm:noise-diffusion) by tightness and the uniqueness of the Stieltjes
transform. Here the conclusion is reached quantitatively (`Kpz.Noise.cauchy_of_stieltjes`):

* by symmetry only the even part of the test function matters, and an even function of `y` is a
  function of `x = 1 / (1 + y²) ∈ (0, 1]`;
* the functions `φ_c(x) = c x / (1 + (c - 1) x)` (`c > 1`), which are `c / (c + y²)` at
  `x = 1 / (1 + y²)`, together with `1` span a dense subspace of `C([0, 1])`: the closure of their
  span is closed under products, by the partial fractions `φ_a φ_b = (b φ_a - a φ_b) / (b - a)`
  and the limit `b → a`, so the Stone–Weierstrass theorem applies (`Kpz.Noise.stFn`,
  `Kpz.Noise.mem_closure_stSpan`);
* the part of the test function near `x = 0` (large `|y|`) is bounded by the tail function
  `1 - s₀²/(s₀² + y²)`, whose integral is again a Stieltjes value.

Hence for each bounded continuous `f` and `ε > 0` finitely many Stieltjes values, known to
precision `η`, pin down `∫ f dν` to precision `ε`. The uniqueness of the frequency law follows from
the uniqueness theorem for characteristic functions. -/

noncomputable section
open MeasureTheory Filter Topology Real unitInterval
open scoped ComplexConjugate

namespace Kpz.Noise

/-! ### The Cauchy density -/

/-- The integral `∫ F(y) dy / (π (1 + y²))` of a function against the Cauchy density. -/
def cauchyInt (F : ℝ → ℝ) : ℝ := ∫ y, F y / (π * (1 + y ^ 2))

theorem cauchy_den_pos (y : ℝ) : 0 < π * (1 + y ^ 2) := by positivity

theorem integrable_cauchy {F : ℝ → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ y, |F y| ≤ M) :
    Integrable (fun y => F y / (π * (1 + y ^ 2))) := by
  refine (integrable_inv_one_add_sq.const_mul (M / π)).mono'
    (hF.div (by fun_prop) fun y => (cauchy_den_pos y).ne').aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (cauchy_den_pos y), div_le_iff₀ (cauchy_den_pos y)]
  have h1 : 0 < 1 + y ^ 2 := by positivity
  calc |F y| ≤ M := hM y
    _ = M / π * (1 + y ^ 2)⁻¹ * (π * (1 + y ^ 2)) := by field_simp

theorem cauchyInt_const (c : ℝ) : cauchyInt (fun _ => c) = c := by
  unfold cauchyInt
  have : (fun y : ℝ => c / (π * (1 + y ^ 2))) = fun y => (c / π) * (1 + y ^ 2)⁻¹ := by
    funext y
    have h1 : 0 < 1 + y ^ 2 := by positivity
    field_simp
  rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp

theorem cauchyInt_add {F G : ℝ → ℝ} (hF : Integrable (fun y => F y / (π * (1 + y ^ 2))))
    (hG : Integrable (fun y => G y / (π * (1 + y ^ 2)))) :
    cauchyInt (fun y => F y + G y) = cauchyInt F + cauchyInt G := by
  unfold cauchyInt
  rw [← integral_add hF hG]
  congr 1
  funext y
  rw [add_div]

theorem cauchyInt_sub {F G : ℝ → ℝ} (hF : Integrable (fun y => F y / (π * (1 + y ^ 2))))
    (hG : Integrable (fun y => G y / (π * (1 + y ^ 2)))) :
    cauchyInt (fun y => F y - G y) = cauchyInt F - cauchyInt G := by
  unfold cauchyInt
  rw [← integral_sub hF hG]
  congr 1
  funext y
  rw [sub_div]

theorem cauchyInt_mul (c : ℝ) (F : ℝ → ℝ) : cauchyInt (fun y => c * F y) = c * cauchyInt F := by
  unfold cauchyInt
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [mul_div_assoc]

theorem abs_cauchyInt_le {F G : ℝ → ℝ} (hG : Integrable (fun y => G y / (π * (1 + y ^ 2))))
    (h : ∀ y, |F y| ≤ G y) : |cauchyInt F| ≤ cauchyInt G := by
  unfold cauchyInt
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (cauchy_den_pos y)]
  exact div_le_div_of_nonneg_right (h y) (cauchy_den_pos y).le

theorem integrable_inv_sq_add_sq {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : ℝ => (s ^ 2 + y ^ 2)⁻¹) := by
  have h : (fun y : ℝ => (s ^ 2 + y ^ 2)⁻¹) = fun y => (s ^ 2)⁻¹ * (1 + (y / s) ^ 2)⁻¹ := by
    funext y
    have : 0 < s ^ 2 + y ^ 2 := by positivity
    field_simp
  rw [h]
  exact (integrable_inv_one_add_sq.comp_div hs.ne').const_mul _

theorem integral_inv_sq_add_sq {s : ℝ} (hs : 0 < s) : ∫ y : ℝ, (s ^ 2 + y ^ 2)⁻¹ = π / s := by
  have h : (fun y : ℝ => (s ^ 2 + y ^ 2)⁻¹) = fun y => (s ^ 2)⁻¹ * (1 + (y / s) ^ 2)⁻¹ := by
    funext y
    have : 0 < s ^ 2 + y ^ 2 := by positivity
    field_simp
  rw [h, integral_const_mul, Measure.integral_comp_div (fun y => (1 + y ^ 2)⁻¹) s,
    integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
  field_simp

/-- The Stieltjes transform of the Cauchy law: `∫ s/(s² + y²) dy/(π(1+y²)) = 1/(1+s)`. -/
theorem cauchyInt_stieltjes {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    cauchyInt (fun y => s / (s ^ 2 + y ^ 2)) = 1 / (1 + s) := by
  unfold cauchyInt
  have h1 : 1 - s ^ 2 ≠ 0 := by
    have : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hs1)) (by positivity)
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have e : (fun y : ℝ => s / (s ^ 2 + y ^ 2) / (π * (1 + y ^ 2))) =
      fun y => s / (π * (1 - s ^ 2)) * ((s ^ 2 + y ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) := by
    funext y
    have : 0 < s ^ 2 + y ^ 2 := by positivity
    have : 0 < 1 + y ^ 2 := by positivity
    field_simp
    ring
  rw [e, integral_const_mul, integral_sub (integrable_inv_sq_add_sq hs) integrable_inv_one_add_sq,
    integral_inv_sq_add_sq hs, integral_univ_inv_one_add_sq]
  have : 1 + s ≠ 0 := by positivity
  field_simp
  ring

/-! ### Stone–Weierstrass on the unit interval -/

/-- The point `1 / (1 + y²)` of the unit interval. -/
def cauchyX (y : ℝ) : I :=
  ⟨1 / (1 + y ^ 2), by positivity, by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]⟩

theorem cauchyX_coe (y : ℝ) : (cauchyX y : ℝ) = 1 / (1 + y ^ 2) := rfl

theorem continuous_cauchyX : Continuous cauchyX := by
  apply Continuous.subtype_mk
  exact continuous_const.div (continuous_const.add (continuous_pow 2))
    fun y => (show (0 : ℝ) < 1 + y ^ 2 by positivity).ne'

theorem stFn_den_pos (c : ℝ) (x : I) : 0 < 1 + |c - 1| * (x : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := x.2.1
  nlinarith [abs_nonneg (c - 1), mul_nonneg (abs_nonneg (c - 1)) h0]

/-- The functions `φ_c(x) = c x / (1 + |c - 1| x)` on the unit interval. For `c ≥ 1` and
`x = 1 / (1 + y²)` one has `φ_c(x) = c / (c + y²)`. -/
def stFn (c : ℝ) : C(I, ℝ) where
  toFun x := c * x / (1 + |c - 1| * x)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).div
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    fun x => (stFn_den_pos c x).ne'

theorem stFn_apply (c : ℝ) (x : I) : stFn c x = c * x / (1 + |c - 1| * x) := rfl

theorem stFn_cauchyX {c : ℝ} (hc : 1 ≤ c) (y : ℝ) : stFn c (cauchyX y) = c / (c + y ^ 2) := by
  rw [stFn_apply, abs_of_nonneg (by linarith), cauchyX_coe]
  have : 0 < 1 + y ^ 2 := by positivity
  have : 0 < c + y ^ 2 := by positivity
  field_simp
  ring

theorem stFn_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    stFn a * stFn b = (b - a)⁻¹ • (b • stFn a - a • stFn b) := by
  ext x
  have hDa := stFn_den_pos a x
  have hDb := stFn_den_pos b x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    stFn_apply, smul_eq_mul] at hDa hDb ⊢
  rw [abs_of_nonneg (sub_nonneg.2 ha)] at hDa ⊢
  rw [abs_of_nonneg (sub_nonneg.2 hb)] at hDb ⊢
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  set A := 1 + (a - 1) * (x : ℝ) with hAdef
  set B := 1 + (b - 1) * (x : ℝ) with hBdef
  have hBA : B = A + (b - a) * x := by rw [hAdef, hBdef]; ring
  have hA := hDa.ne'
  have hB := hDb.ne'
  clear_value A B
  field_simp
  rw [hBA]
  ring

theorem abs_stFn_le {a : ℝ} (ha : 1 ≤ a) (x : I) : |stFn a x| ≤ 1 := by
  have hD := stFn_den_pos a x
  rw [abs_of_nonneg (sub_nonneg.2 ha)] at hD
  have h0 : (0 : ℝ) ≤ x := x.2.1
  have h1 : (x : ℝ) ≤ 1 := x.2.2
  rw [stFn_apply, abs_of_nonneg (sub_nonneg.2 ha), abs_div, abs_of_pos hD,
    div_le_one hD, abs_of_nonneg (by positivity)]
  nlinarith

theorem abs_stFn_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : I) :
    |stFn a x - stFn b x| ≤ |a - b| := by
  have hDa := stFn_den_pos a x
  have hDb := stFn_den_pos b x
  rw [abs_of_nonneg (sub_nonneg.2 ha)] at hDa
  rw [abs_of_nonneg (sub_nonneg.2 hb)] at hDb
  have h0 : (0 : ℝ) ≤ x := x.2.1
  have h1 : (x : ℝ) ≤ 1 := x.2.2
  have e : stFn a x - stFn b x =
      (a - b) * (x * (1 - x) / ((1 + (a - 1) * x) * (1 + (b - 1) * x))) := by
    rw [stFn_apply, stFn_apply, abs_of_nonneg (sub_nonneg.2 ha), abs_of_nonneg (sub_nonneg.2 hb)]
    field_simp
    ring
  have hp : 0 < (1 + (a - 1) * x) * (1 + (b - 1) * x) := mul_pos hDa hDb
  have k0 : 0 ≤ x * (1 - x) / ((1 + (a - 1) * x) * (1 + (b - 1) * x)) :=
    div_nonneg (mul_nonneg h0 (by linarith)) hp.le
  have k1 : x * (1 - x) / ((1 + (a - 1) * x) * (1 + (b - 1) * x)) ≤ 1 := by
    rw [div_le_one hp]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) h0, mul_nonneg (sub_nonneg.2 hb) h0,
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha) h0) (mul_nonneg (sub_nonneg.2 hb) h0)]
  rw [e, abs_mul, abs_of_nonneg k0]
  exact mul_le_of_le_one_right (abs_nonneg _) k1

/-- The generators: the constant `1` and the functions `φ_c` with `c > 1`. -/
def stGens : Set C(I, ℝ) := {f | f = 1 ∨ ∃ c : ℝ, 1 < c ∧ f = stFn c}

/-- The span of the generators. -/
abbrev stSpan : Submodule ℝ C(I, ℝ) := Submodule.span ℝ stGens

theorem stFn_mem_span {c : ℝ} (hc : 1 < c) : stFn c ∈ stSpan :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem stFn_sq_mem {a : ℝ} (ha : 1 < a) : stFn a * stFn a ∈ stSpan.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨stFn a * stFn (a + ε / 2), ?_, ?_⟩
  · rw [stFn_mul ha.le (by linarith) (ne_of_lt (by linarith))]
    exact stSpan.smul_mem _ (stSpan.sub_mem (stSpan.smul_mem _ (stFn_mem_span ha))
      (stSpan.smul_mem _ (stFn_mem_span (by linarith))))
  · refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun x => ?_) (half_lt_self hε)
    rw [Real.dist_eq, ContinuousMap.mul_apply, ContinuousMap.mul_apply, ← mul_sub, abs_mul]
    calc |stFn a x| * |stFn a x - stFn (a + ε / 2) x| ≤ 1 * |a - (a + ε / 2)| :=
          mul_le_mul (abs_stFn_le ha.le x) (abs_stFn_sub_le ha.le (by linarith) x)
            (abs_nonneg _) zero_le_one
      _ = ε / 2 := by
          rw [one_mul, show a - (a + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]

theorem gen_mul_gen_mem_closure {f g : C(I, ℝ)} (hf : f ∈ stGens) (hg : g ∈ stGens) :
    f * g ∈ stSpan.topologicalClosure := by
  rcases hf with rfl | ⟨a, ha, rfl⟩
  · rw [one_mul]
    exact stSpan.le_topologicalClosure (Submodule.subset_span hg)
  rcases hg with rfl | ⟨b, hb, rfl⟩
  · rw [mul_one]
    exact stSpan.le_topologicalClosure (stFn_mem_span ha)
  by_cases hab : a = b
  · subst hab
    exact stFn_sq_mem ha
  · rw [stFn_mul ha.le hb.le hab]
    exact stSpan.le_topologicalClosure (stSpan.smul_mem _ (stSpan.sub_mem
      (stSpan.smul_mem _ (stFn_mem_span ha)) (stSpan.smul_mem _ (stFn_mem_span hb))))

theorem mul_mem_closure_of_mem_span {f g : C(I, ℝ)} (hf : f ∈ stSpan) (hg : g ∈ stSpan) :
    f * g ∈ stSpan.topologicalClosure := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    induction hg using Submodule.span_induction with
    | mem g hg' => exact gen_mul_gen_mem_closure hf' hg'
    | zero => rw [mul_zero]; exact zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c g _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul c f _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem mul_mem_closure_span {f g : C(I, ℝ)} (hf : f ∈ stSpan.topologicalClosure)
    (hg : g ∈ stSpan.topologicalClosure) : f * g ∈ stSpan.topologicalClosure := by
  have hC : IsClosed (stSpan.topologicalClosure : Set C(I, ℝ)) := stSpan.isClosed_topologicalClosure
  have h1 : ∀ g ∈ stSpan, ∀ f ∈ stSpan.topologicalClosure, f * g ∈ stSpan.topologicalClosure := by
    intro g hg f hf
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf
    have := map_mem_closure (continuous_id.mul continuous_const :
      Continuous fun f : C(I, ℝ) => f * g) hf (fun f' hf' => mul_mem_closure_of_mem_span hf' hg)
    rwa [hC.closure_eq] at this
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hg
  have := map_mem_closure (continuous_const.mul continuous_id :
    Continuous fun g : C(I, ℝ) => f * g) hg (fun g' hg' => h1 g' hg' f hf)
  rwa [hC.closure_eq] at this

/-- **Stone–Weierstrass**: the span of the generators is dense. -/
theorem mem_closure_stSpan (h : C(I, ℝ)) : h ∈ stSpan.topologicalClosure := by
  let S : Subalgebra ℝ C(I, ℝ) := stSpan.topologicalClosure.toSubalgebra
    (stSpan.le_topologicalClosure (Submodule.subset_span (Or.inl rfl)))
    (fun f g hf hg => mul_mem_closure_span hf hg)
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    refine ⟨stFn 2, ⟨stFn 2, stSpan.le_topologicalClosure (stFn_mem_span one_lt_two), rfl⟩, ?_⟩
    intro hxy'
    apply hxy
    have hx := stFn_den_pos 2 x
    have hy := stFn_den_pos 2 y
    simp only [stFn_apply] at hxy' hx hy
    rw [div_eq_div_iff hx.ne' hy.ne'] at hxy'
    norm_num at hxy'
    apply Subtype.ext
    nlinarith
  have hS := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hmem : h ∈ S.topologicalClosure := hS ▸ Algebra.mem_top
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at hmem
  have e : (S : Set C(I, ℝ)) = stSpan.topologicalClosure := rfl
  rw [e, stSpan.isClosed_topologicalClosure.closure_eq] at hmem
  exact hmem

/-! ### Functions of `1/(1+y²)` controlled by finitely many Stieltjes values -/

/-- The Stieltjes kernel `g_s(y) = s / (s² + y²)`. -/
def stieltjes (s y : ℝ) : ℝ := s / (s ^ 2 + y ^ 2)

theorem stieltjes_nonneg {s : ℝ} (hs : 0 < s) (y : ℝ) : 0 ≤ stieltjes s y := by
  unfold stieltjes; positivity

theorem stieltjes_le {s : ℝ} (hs : 0 < s) (y : ℝ) : stieltjes s y ≤ 1 / s := by
  unfold stieltjes
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [sq_nonneg y]

theorem continuous_stieltjes {s : ℝ} (hs : 0 < s) : Continuous (stieltjes s) :=
  continuous_const.div (continuous_const.add (continuous_pow 2))
    fun y => (show (0 : ℝ) < s ^ 2 + y ^ 2 by positivity).ne'

theorem integrable_of_cont_bdd {ν : Measure ℝ} [IsProbabilityMeasure ν] {F : ℝ → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : ∀ y, |F y| ≤ M) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall hM)

/-- The continuous function `h` of `x = 1/(1+y²)` is controlled by finitely many values of the
Stieltjes transform: for every `ε > 0` there are `η > 0` and finitely many `s > 1` such that
`|∫ h(x(y)) dν(y) - ∫ h(x(y)) dy/(π(1+y²))| < ε` for every probability measure `ν` whose
Stieltjes transform is `η`-close to `1/(1+s)` at these `s`. -/
def StControlled (h : C(I, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ T : Finset ℝ, (∀ s ∈ T, 1 < s) ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ s ∈ T, |∫ y, stieltjes s y ∂ν - 1 / (1 + s)| < η) →
      |∫ y, h (cauchyX y) ∂ν - cauchyInt (fun y => h (cauchyX y))| < ε

theorem abs_comp_cauchyX_le (h : C(I, ℝ)) (y : ℝ) : |h (cauchyX y)| ≤ ‖h‖ := by
  rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _

theorem continuous_comp_cauchyX (h : C(I, ℝ)) : Continuous fun y => h (cauchyX y) :=
  h.continuous.comp continuous_cauchyX

theorem integrable_comp_cauchyX {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : C(I, ℝ)) :
    Integrable (fun y => h (cauchyX y)) ν :=
  integrable_of_cont_bdd (continuous_comp_cauchyX h) (abs_comp_cauchyX_le h)

theorem integrable_cauchy_comp_cauchyX (h : C(I, ℝ)) :
    Integrable (fun y => h (cauchyX y) / (π * (1 + y ^ 2))) :=
  integrable_cauchy (continuous_comp_cauchyX h) (abs_comp_cauchyX_le h)

theorem stControlled_one : StControlled 1 := by
  intro ε hε
  refine ⟨1, one_pos, ∅, by simp, fun ν hν _ => ?_⟩
  simp only [ContinuousMap.one_apply, integral_const, probReal_univ, smul_eq_mul, mul_one,
    cauchyInt_const, sub_self, abs_zero]
  exact hε

theorem stControlled_fn {c : ℝ} (hc : 1 < c) : StControlled (stFn c) := by
  intro ε hε
  set s := √c with hsdef
  have hs1 : 1 < s := by rw [hsdef, Real.lt_sqrt zero_le_one]; simpa using hc
  have hs0 : 0 < s := lt_trans one_pos hs1
  have hsc : s ^ 2 = c := Real.sq_sqrt (by linarith)
  refine ⟨ε / s, by positivity, {s}, by simpa using hs1, fun ν hν hT => ?_⟩
  have h1 := hT s (Finset.mem_singleton_self s)
  have e : ∀ y, stFn c (cauchyX y) = s * stieltjes s y := fun y => by
    rw [stFn_cauchyX hc.le, stieltjes, ← hsc]
    have : 0 < s ^ 2 + y ^ 2 := by positivity
    field_simp
  simp_rw [e]
  rw [integral_const_mul, cauchyInt_mul, show cauchyInt (stieltjes s) = 1 / (1 + s) from
    cauchyInt_stieltjes hs0 (ne_of_gt hs1), ← mul_sub, abs_mul, abs_of_pos hs0]
  calc s * |∫ y, stieltjes s y ∂ν - 1 / (1 + s)| < s * (ε / s) := mul_lt_mul_of_pos_left h1 hs0
    _ = ε := by field_simp

theorem stControlled_add {h₁ h₂ : C(I, ℝ)} (c₁ : StControlled h₁) (c₂ : StControlled h₂) :
    StControlled (h₁ + h₂) := by
  intro ε hε
  obtain ⟨η₁, hη₁, T₁, hT₁, k₁⟩ := c₁ (ε / 2) (by positivity)
  obtain ⟨η₂, hη₂, T₂, hT₂, k₂⟩ := c₂ (ε / 2) (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, T₁ ∪ T₂, fun s hs => ?_, fun ν hν hT => ?_⟩
  · rcases Finset.mem_union.1 hs with h | h
    · exact hT₁ s h
    · exact hT₂ s h
  have a₁ := k₁ ν hν fun s hs =>
    lt_of_lt_of_le (hT s (Finset.mem_union_left _ hs)) (min_le_left _ _)
  have a₂ := k₂ ν hν fun s hs =>
    lt_of_lt_of_le (hT s (Finset.mem_union_right _ hs)) (min_le_right _ _)
  simp only [ContinuousMap.add_apply]
  rw [integral_add (integrable_comp_cauchyX h₁) (integrable_comp_cauchyX h₂),
    cauchyInt_add (integrable_cauchy_comp_cauchyX h₁) (integrable_cauchy_comp_cauchyX h₂)]
  calc |∫ y, h₁ (cauchyX y) ∂ν + ∫ y, h₂ (cauchyX y) ∂ν -
        (cauchyInt (fun y => h₁ (cauchyX y)) + cauchyInt (fun y => h₂ (cauchyX y)))|
      = |(∫ y, h₁ (cauchyX y) ∂ν - cauchyInt (fun y => h₁ (cauchyX y))) +
          (∫ y, h₂ (cauchyX y) ∂ν - cauchyInt (fun y => h₂ (cauchyX y)))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add a₁ a₂
    _ = ε := by ring

theorem stControlled_smul (a : ℝ) {h : C(I, ℝ)} (c : StControlled h) : StControlled (a • h) := by
  intro ε hε
  obtain ⟨η, hη, T, hT, k⟩ := c (ε / (|a| + 1)) (by positivity)
  refine ⟨η, hη, T, hT, fun ν hν hT' => ?_⟩
  have a₁ := k ν hν hT'
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_const_mul, cauchyInt_mul, ← mul_sub, abs_mul]
  calc |a| * |∫ y, h (cauchyX y) ∂ν - cauchyInt (fun y => h (cauchyX y))| ≤ |a| * (ε / (|a| + 1)) :=
        mul_le_mul_of_nonneg_left a₁.le (abs_nonneg a)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg a]

theorem stControlled_zero : StControlled 0 := by
  have := stControlled_smul 0 stControlled_one
  rwa [zero_smul] at this

theorem stControlled_of_approx {h : C(I, ℝ)}
    (happ : ∀ δ : ℝ, 0 < δ → ∃ h' : C(I, ℝ), dist h h' < δ ∧ StControlled h') : StControlled h := by
  intro ε hε
  obtain ⟨h', hd, c'⟩ := happ (ε / 3) (by positivity)
  obtain ⟨η, hη, T, hT, k⟩ := c' (ε / 3) (by positivity)
  refine ⟨η, hη, T, hT, fun ν hν hT' => ?_⟩
  have a₁ := k ν hν hT'
  have hpt : ∀ y, |h (cauchyX y) - h' (cauchyX y)| ≤ dist h h' := fun y => by
    rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
  have b₁ : |∫ y, h (cauchyX y) ∂ν - ∫ y, h' (cauchyX y) ∂ν| ≤ dist h h' := by
    rw [← integral_sub (integrable_comp_cauchyX h) (integrable_comp_cauchyX h'), ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := dist h h')
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hpt y)
    simpa using this
  have b₂ : |cauchyInt (fun y => h (cauchyX y)) - cauchyInt (fun y => h' (cauchyX y))| ≤
      dist h h' := by
    rw [← cauchyInt_sub (integrable_cauchy_comp_cauchyX h) (integrable_cauchy_comp_cauchyX h')]
    have := abs_cauchyInt_le (F := fun y => h (cauchyX y) - h' (cauchyX y))
      (G := fun _ => dist h h')
      (integrable_cauchy continuous_const (fun y => le_of_eq (abs_of_nonneg dist_nonneg))) hpt
    rwa [cauchyInt_const] at this
  calc |∫ y, h (cauchyX y) ∂ν - cauchyInt (fun y => h (cauchyX y))|
      = |(∫ y, h (cauchyX y) ∂ν - ∫ y, h' (cauchyX y) ∂ν) +
          (∫ y, h' (cauchyX y) ∂ν - cauchyInt (fun y => h' (cauchyX y))) +
          (cauchyInt (fun y => h' (cauchyX y)) - cauchyInt (fun y => h (cauchyX y)))| := by ring_nf
    _ ≤ |∫ y, h (cauchyX y) ∂ν - ∫ y, h' (cauchyX y) ∂ν| +
          |∫ y, h' (cauchyX y) ∂ν - cauchyInt (fun y => h' (cauchyX y))| +
          |cauchyInt (fun y => h' (cauchyX y)) - cauchyInt (fun y => h (cauchyX y))| :=
        abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (cauchyInt _)]
        have := hd
        linarith
    _ = ε := by ring

theorem stControlled_of_mem_span {h : C(I, ℝ)} (hh : h ∈ stSpan) : StControlled h := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨c, hc, rfl⟩
    · exact stControlled_one
    · exact stControlled_fn hc
  | zero => exact stControlled_zero
  | add f g _ _ hf hg => exact stControlled_add hf hg
  | smul a f _ hf => exact stControlled_smul a hf

/-- Every continuous function of `x = 1/(1+y²)` is controlled by finitely many values of the
Stieltjes transform. -/
theorem stControlled (h : C(I, ℝ)) : StControlled h := by
  apply stControlled_of_approx
  intro δ hδ
  have hmem := mem_closure_stSpan h
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨w, hw, hd⟩ := hmem δ hδ
  exact ⟨w, hd, stControlled_of_mem_span hw⟩

/-! ### Symmetric laws with Cauchy Stieltjes values are close to the Cauchy law -/

/-- **Finitely many Stieltjes values determine the Cauchy law, quantitatively.** For a bounded
continuous `f` and `ε > 0` there are `η > 0` and finitely many `s > 0` such that every symmetric
probability measure `ν` with `|∫ s/(s² + y²) dν(y) - 1/(1+s)| < η` at these `s` satisfies
`|∫ f dν - ∫ f(y) dy / (π (1 + y²))| < ε`. -/
theorem cauchy_of_stieltjes {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ T : Finset ℝ, (∀ s ∈ T, 0 < s) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν.map (fun y => -y) = ν →
        (∀ s ∈ T, |∫ y, s / (s ^ 2 + y ^ 2) ∂ν - 1 / (1 + s)| < η) →
        |∫ y, f y ∂ν - ∫ y, f y / (π * (1 + y ^ 2))| < ε := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  -- the even part of `f`
  set fe : ℝ → ℝ := fun y => (f y + f (-y)) / 2 with hfe
  have hfe_cont : Continuous fe := (hf.add (hf.comp continuous_neg)).div_const 2
  have hfe_bd : ∀ y, |fe y| ≤ M := fun y => by
    rw [hfe, abs_div, abs_two, div_le_iff₀ two_pos]
    calc |f y + f (-y)| ≤ |f y| + |f (-y)| := abs_add_le _ _
      _ ≤ M + M := add_le_add (hM y) (hM (-y))
      _ = M * 2 := by ring
  have hfe_even : ∀ y, fe (-y) = fe y := fun y => by rw [hfe]; dsimp only; rw [neg_neg, add_comm]
  -- the cutoff scale
  set s₀ : ℝ := 24 * M / ε + 2 with hs₀
  have hs₀1 : 1 < s₀ := by have : 0 ≤ 24 * M / ε := by positivity
                           linarith
  have hs₀0 : 0 < s₀ := by linarith
  have hkey : 8 * M / (1 + s₀) ≤ ε / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : ε * (1 + s₀) = 24 * M + 3 * ε := by rw [hs₀]; field_simp; ring
    linarith
  set δ : ℝ := 1 / (1 + s₀ ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- a continuous function of `x = 1/(1+y²)` equal to `fe` for `y² ≤ s₀²`
  let ht : C(I, ℝ) := ⟨fun x => fe (√(1 / max (x : ℝ) δ - 1)),
    hfe_cont.comp (Real.continuous_sqrt.comp ((continuous_const.div
      (continuous_subtype_val.max continuous_const)
      fun x => (lt_of_lt_of_le hδ0 (le_max_right _ _)).ne').sub continuous_const))⟩
  have ht_apply : ∀ x : I, ht x = fe (√(1 / max (x : ℝ) δ - 1)) := fun x => rfl
  have ht_bd : ∀ x, |ht x| ≤ M := fun x => hfe_bd _
  have ht_eq : ∀ y, y ^ 2 ≤ s₀ ^ 2 → ht (cauchyX y) = fe y := by
    intro y hy
    rw [ht_apply, cauchyX_coe]
    have h1 : δ ≤ 1 / (1 + y ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [max_eq_left h1, one_div_one_div, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, hfe_even]
  -- the tail function `1 - s₀ g_{s₀}(y) = y² / (s₀² + y²)`
  set Tf : ℝ → ℝ := fun y => 1 - s₀ * stieltjes s₀ y with hTf
  have hTf_cont : Continuous Tf :=
    continuous_const.sub (continuous_const.mul (continuous_stieltjes hs₀0))
  have hTf_nonneg : ∀ y, 0 ≤ Tf y := fun y => by
    have h1 := stieltjes_le hs₀0 y
    have h2 : s₀ * stieltjes s₀ y ≤ 1 := by
      calc s₀ * stieltjes s₀ y ≤ s₀ * (1 / s₀) := mul_le_mul_of_nonneg_left h1 hs₀0.le
        _ = 1 := by field_simp
    show 0 ≤ 1 - s₀ * stieltjes s₀ y
    linarith
  have hTf_le : ∀ y, Tf y ≤ 1 := fun y => by
    show 1 - s₀ * stieltjes s₀ y ≤ 1
    nlinarith [stieltjes_nonneg hs₀0 y]
  have hb4 : ∀ y, |4 * M * Tf y| ≤ 4 * M := fun y => by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hTf_nonneg y))]
    exact mul_le_of_le_one_right (by positivity) (hTf_le y)
  have hTf_abs : ∀ y, |Tf y| ≤ 1 := fun y => by rw [abs_of_nonneg (hTf_nonneg y)]; exact hTf_le y
  have hcut : ∀ y, |fe y - ht (cauchyX y)| ≤ 4 * M * Tf y := by
    intro y
    by_cases hy : y ^ 2 ≤ s₀ ^ 2
    · rw [ht_eq y hy, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hTf_nonneg y)
    · push Not at hy
      have hT2 : 1 / 2 ≤ Tf y := by
        have hden : 0 < s₀ ^ 2 + y ^ 2 := by positivity
        have e : s₀ * stieltjes s₀ y = s₀ ^ 2 / (s₀ ^ 2 + y ^ 2) := by unfold stieltjes; ring
        have h2 : s₀ ^ 2 / (s₀ ^ 2 + y ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden two_pos]; linarith
        show 1 / 2 ≤ 1 - s₀ * stieltjes s₀ y
        linarith
      calc |fe y - ht (cauchyX y)| ≤ |fe y| + |ht (cauchyX y)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hfe_bd y) (ht_bd _)
        _ = 4 * M * (1 / 2) := by ring
        _ ≤ 4 * M * Tf y := mul_le_mul_of_nonneg_left hT2 (by positivity)
  -- the cut-off function is controlled by finitely many Stieltjes values
  obtain ⟨η₁, hη₁, T₁, hT₁, k₁⟩ := stControlled ht (ε / 3) (by positivity)
  refine ⟨min η₁ (1 / (s₀ * (1 + s₀))), lt_min hη₁ (by positivity), insert s₀ T₁, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | h
    · exact hs₀0
    · exact lt_trans one_pos (hT₁ s h)
  intro ν hν hsym hT
  have a₁ := k₁ ν hν fun s hs =>
    lt_of_lt_of_le (hT s (Finset.mem_insert_of_mem hs)) (min_le_left _ _)
  have hs₀T : |∫ y, stieltjes s₀ y ∂ν - 1 / (1 + s₀)| < 1 / (s₀ * (1 + s₀)) :=
    lt_of_lt_of_le (hT s₀ (Finset.mem_insert_self _ _)) (min_le_right _ _)
  -- symmetrization
  have hsymf : ∫ y, f y ∂ν = ∫ y, fe y ∂ν := by
    have h1 : ∫ y, f (-y) ∂ν = ∫ y, f y ∂ν := by
      conv_rhs => rw [← hsym]
      rw [integral_map (φ := fun y : ℝ => -y) measurable_neg.aemeasurable
        hf.aestronglyMeasurable]
    rw [hfe, integral_div, integral_add (integrable_of_cont_bdd hf hM)
      (integrable_of_cont_bdd (F := fun y => f (-y)) (hf.comp continuous_neg) fun y => hM (-y)), h1]
    ring
  have hsymc : cauchyInt f = cauchyInt fe := by
    have h1 : cauchyInt (fun y => f (-y)) = cauchyInt f := by
      unfold cauchyInt
      have := integral_neg_eq_self (fun y => f y / (π * (1 + y ^ 2))) volume
      simpa only [neg_sq] using this
    rw [hfe, show (fun y => (f y + f (-y)) / 2) = fun y => (1 / 2) * (f y + f (-y)) from
      funext fun y => by ring, cauchyInt_mul, cauchyInt_add (integrable_cauchy hf hM)
      (integrable_cauchy (F := fun y => f (-y)) (hf.comp continuous_neg) fun y => hM (-y)), h1]
    ring
  -- the tail integrals
  have hTν : ∫ y, Tf y ∂ν ≤ 2 / (1 + s₀) := by
    have hgi : Integrable (stieltjes s₀) ν := integrable_of_cont_bdd (continuous_stieltjes hs₀0)
      fun y => by rw [abs_of_nonneg (stieltjes_nonneg hs₀0 y)]; exact stieltjes_le hs₀0 y
    rw [hTf, integral_sub (integrable_const _) (hgi.const_mul s₀), integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul]
    have h3 := (abs_lt.1 hs₀T).1
    have h5 := mul_lt_mul_of_pos_left h3 hs₀0
    have e1 : s₀ * -(1 / (s₀ * (1 + s₀))) = -(1 / (1 + s₀)) := by field_simp
    have e2 : s₀ * (∫ y, stieltjes s₀ y ∂ν - 1 / (1 + s₀)) =
        s₀ * ∫ y, stieltjes s₀ y ∂ν - (1 - 1 / (1 + s₀)) := by field_simp; ring
    have e3 : 2 / (1 + s₀) = 2 * (1 / (1 + s₀)) := by ring
    rw [e1, e2] at h5
    linarith
  have hTc : cauchyInt Tf = 1 / (1 + s₀) := by
    rw [hTf, cauchyInt_sub (integrable_cauchy (F := fun _ => (1 : ℝ)) continuous_const
      fun _ => le_of_eq (abs_one))
      (integrable_cauchy (F := fun y => s₀ * stieltjes s₀ y)
        (continuous_const.mul (continuous_stieltjes hs₀0)) (M := s₀ * (1 / s₀))
        fun y => by
          rw [abs_mul, abs_of_pos hs₀0, abs_of_nonneg (stieltjes_nonneg hs₀0 y)]
          exact mul_le_mul_of_nonneg_left (stieltjes_le hs₀0 y) hs₀0.le),
      cauchyInt_const, cauchyInt_mul, show cauchyInt (stieltjes s₀) = 1 / (1 + s₀) from
        cauchyInt_stieltjes hs₀0 (ne_of_gt hs₀1)]
    field_simp
    ring
  have bA : |∫ y, fe y ∂ν - ∫ y, ht (cauchyX y) ∂ν| ≤ ε / 3 := by
    rw [← integral_sub (integrable_of_cont_bdd hfe_cont hfe_bd) (integrable_comp_cauchyX ht),
      ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le
      (integrable_of_cont_bdd (F := fun y => 4 * M * Tf y) (continuous_const.mul hTf_cont) hb4)
      (Eventually.of_forall fun y => ?_)) ?_
    · rw [Real.norm_eq_abs]; exact hcut y
    · rw [integral_const_mul]
      calc 4 * M * ∫ y, Tf y ∂ν ≤ 4 * M * (2 / (1 + s₀)) :=
            mul_le_mul_of_nonneg_left hTν (by positivity)
        _ = 8 * M / (1 + s₀) := by ring
        _ ≤ ε / 3 := hkey
  have bC : |cauchyInt (fun y => ht (cauchyX y)) - cauchyInt fe| ≤ ε / 3 := by
    rw [← cauchyInt_sub (integrable_cauchy_comp_cauchyX ht) (integrable_cauchy hfe_cont hfe_bd)]
    refine le_trans (abs_cauchyInt_le (G := fun y => 4 * M * Tf y)
      (integrable_cauchy (F := fun y => 4 * M * Tf y) (continuous_const.mul hTf_cont) hb4)
      fun y => ?_) ?_
    · rw [abs_sub_comm]; exact hcut y
    · rw [cauchyInt_mul, hTc]
      calc 4 * M * (1 / (1 + s₀)) ≤ 8 * M / (1 + s₀) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ ε / 3 := hkey
  show |∫ y, f y ∂ν - cauchyInt f| < ε
  rw [hsymf, hsymc]
  calc |∫ y, fe y ∂ν - cauchyInt fe|
      = |(∫ y, fe y ∂ν - ∫ y, ht (cauchyX y) ∂ν) +
          (∫ y, ht (cauchyX y) ∂ν - cauchyInt (fun y => ht (cauchyX y))) +
          (cauchyInt (fun y => ht (cauchyX y)) - cauchyInt fe)| := by ring_nf
    _ ≤ |∫ y, fe y ∂ν - ∫ y, ht (cauchyX y) ∂ν| +
          |∫ y, ht (cauchyX y) ∂ν - cauchyInt (fun y => ht (cauchyX y))| +
          |cauchyInt (fun y => ht (cauchyX y)) - cauchyInt fe| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### The frequency law of the correlation -/

/-- The characteristic function of a symmetric probability measure is its cosine transform. -/
theorem charFun_eq_integral_cos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun ω => -ω) = μ) (t : ℝ) :
    charFun μ t = ((∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ) := by
  have hneg : (fun ω : ℝ => -ω) = fun ω => (-1 : ℝ) * ω := funext fun ω => by ring
  have h1 : charFun μ (-t) = charFun μ t := by
    conv_rhs => rw [← hsym, hneg, charFun_map_mul]
    rw [neg_one_mul]
  rw [charFun_neg] at h1
  have hint : Integrable (fun ω : ℝ => Complex.exp (t * ω * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun ω => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  apply Complex.ext
  · rw [Complex.ofReal_re, charFun_apply_real]
    have h3 := integral_re hint
    simp only [RCLike.re_to_complex] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only []
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  · rw [Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.1 h1

/-- A symmetric probability measure on `ℝ` is determined by its cosine transform on `t ≥ 0`. In
particular the frequency law `μ_{L,k}` of lem:noise-pd is unique. -/
theorem eq_of_integral_cos {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.map (fun ω => -ω) = μ) (hν : ν.map (fun ω => -ω) = ν)
    (h : ∀ t : ℝ, 0 ≤ t → ∫ ω, Real.cos (ω * t) ∂μ = ∫ ω, Real.cos (ω * t) ∂ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_eq_integral_cos hμ, charFun_eq_integral_cos hν]
  congr 1
  rcases le_total 0 t with ht | ht
  · exact h t ht
  · have e : ∀ ω : ℝ, Real.cos (ω * t) = Real.cos (ω * (-t)) := fun ω => by
      rw [mul_neg, Real.cos_neg]
    simp_rw [e]
    exact h (-t) (by linarith)

/-- **The rescaled frequency law tends to the Cauchy law** (thm:noise-diffusion (i)). -/
theorem noiseCauchyLimit : NoiseCauchyLimit := by
  intro J r hr f hf hfb ε hε
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨η, hη, T, hT, hmain⟩ := cauchy_of_stieltjes hf hM hε
  obtain ⟨κ₀, hκ₀, hlim⟩ := noiseDiffusionLimit J r hr η hη
  refine ⟨κ₀, hκ₀, ?_⟩
  intro d L q hq hq0 hqt n hn hR hκ μ hμ hsym hcos
  have hL3 : 3 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  have hκpos : 0 < kappa (waveNumber L n) := by
    rw [kappa_eq (by omega) n]
    exact norm_pos_iff.2 (phase_one_ne_one (by omega) hn)
  have h𝒟 : 0 < diffusionConstant J r := by
    unfold diffusionConstant
    positivity
  set κ := kappa (waveNumber L n) with hκdef
  set D := diffusionConstant J r * κ ^ 2 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨-, -, -, -, μ₀, hμ₀, hsym₀, hcos₀, hres₀⟩ :=
    noisePD d L q hq hq0 hqt (by omega) J r hr n
  have hμeq : μ = μ₀ := eq_of_integral_cos hsym hsym₀ fun t ht =>
    Complex.ofReal_injective ((hcos t ht).symm.trans (hcos₀ t ht))
  obtain ⟨C, hC⟩ := noiseDiffusion
  have hg : Measurable fun ω : ℝ => ω / D := measurable_id.div_const D
  set ν := μ.map fun ω : ℝ => ω / D with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hνsym : ν.map (fun y => -y) = ν := by
    rw [hν, Measure.map_map measurable_neg hg]
    conv_rhs => rw [← hsym, Measure.map_map hg measurable_neg]
    congr 1
    funext ω
    simp [Function.comp, neg_div]
  have hstiel : ∀ s ∈ T, |∫ y, s / (s ^ 2 + y ^ 2) ∂ν - 1 / (1 + s)| < η := by
    intro s hs
    have hs0 := hT s hs
    obtain ⟨Y, hY⟩ :=
      (hC d L q hq hq0 hqt J r hr n hn hR s hs0).1.2 (wave L q (waveNumber L n))
    have h1 := hlim d L q hq hq0 hqt n hn hR hκ s hs0 Y hY
    rw [hres₀ (s * diffusionConstant J r * κ ^ 2) (by positivity) Y hY, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    convert h1 using 3
    rw [hν, integral_map (f := fun y => s / (s ^ 2 + y ^ 2)) hg.aemeasurable
      (continuous_stieltjes hs0).aestronglyMeasurable, hμeq, ← integral_const_mul]
    congr 1
    funext ω
    have hw : s * diffusionConstant J r * κ ^ 2 = s * D := by rw [hD]; ring
    rw [hw]
    field_simp
    ring
  have := hmain ν inferInstance hνsym hstiel
  rwa [hν, integral_map hg.aemeasurable hf.aestronglyMeasurable] at this

end Kpz.Noise
