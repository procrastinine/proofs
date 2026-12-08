import Kpz.Fibre.Plancherel
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The unitary `ℋ₀ → L²(𝕋; 𝒦_f)`

Manuscript: sec:fibers.  `𝕋 = TT = ℝ/2πℤ` with the normalized Haar measure
`muT = dk/2π`.

* `fibL2 : ℋ₀ ≃ₗᵢ L²(𝕋, dk/2π; 𝒦_f)`: **the fibre map is unitary** (sec:fibers).  It is the
  composition of `fibEquiv : ℋ₀ ≃ ℓ²(ℤ; 𝒦_f)` with the vector-valued Fourier series
  `(f_j) ↦ Σ_j e^{ijk} f_j`, which is onto (`FL_surjective`; from the density of trigonometric
  polynomials in `L²(𝕋)`, Mathlib `span_fourierLp_closure_eq_top`, and of simple functions).
* `fibL2_local`, `fibC_coe`: for local `B ∈ ℋ₀`, `fibL2 B` is the class of the continuous
  function `k ↦ B[k] = fibK k B`.
* `integral_inner_fibL2`, `integral_norm_sq_fibL2`: Plancherel and its polarization on all of
  `ℋ₀`: `∫ ⟨A[k], B[k]⟩ dk/2π = ⟨A, B⟩`, `∫ ‖B[k]‖² dk/2π = ‖B‖²`.
* `fibL2_Sh`: `𝖲^n` becomes multiplication by `e^{ikn}` (`mulF n`, `coeFn_mulF`).
* `fiber_anchored_L2` (eq:fiber-anchored): for `A ∈ 𝒦_f` and every `C ∈ ℋ₀`,
  `⟨A, C[k]⟩ = Σ_m e^{-ikm} ⟨A, 𝖲^m C⟩` in `L²(𝕋)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Fibre

open Kpz.Setting

variable {d : ℕ} [NeZero d]

instance instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The circle `𝕋 = ℝ/2πℤ`. -/
abbrev TT : Type := AddCircle (2 * Real.pi)

instance instSecondCountableTT : SecondCountableTopology TT := inferInstance

/-- Helps instance search (`ContinuousMap.toLp` into `𝒦_f`): the circle is second countable. -/
instance instSecondCountableEitherTT : SecondCountableTopologyEither TT (Kf d) :=
  secondCountableTopologyEither_of_left _ _

/-- The normalized Haar measure `dk/2π` on `𝕋`. -/
abbrev muT : Measure TT := AddCircle.haarAddCircle

lemma fourier_coe_eq_ph (j : ℤ) (k : ℝ) : fourier j (k : TT) = ph k j := by
  rw [fourier_coe_apply, ph]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma norm_fourier_apply (j : ℤ) (θ : TT) : ‖fourier j θ‖ = 1 := Circle.norm_coe _

lemma inner_self_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-! ### The vector-valued Fourier series (for a general Hilbert space `E`) -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The monomial `θ ↦ e^{ijθ} b`. -/
def fmono (j : ℤ) (b : E) : C(TT, E) :=
  ⟨fun θ => fourier j θ • b, (fourier j).continuous.smul continuous_const⟩

lemma fmono_apply (j : ℤ) (b : E) (θ : TT) : fmono j b θ = fourier j θ • b := rfl

lemma fmono_add (j : ℤ) (a b : E) : fmono j (a + b) = fmono j a + fmono j b :=
  ContinuousMap.ext fun θ => by
    rw [ContinuousMap.add_apply, fmono_apply, fmono_apply, fmono_apply, smul_add]

lemma fmono_smul (j : ℤ) (c : ℂ) (b : E) : fmono j (c • b) = c • fmono j b :=
  ContinuousMap.ext fun θ => by
    rw [ContinuousMap.smul_apply, fmono_apply, fmono_apply, smul_comm]

lemma coeFn_toLp_fmono (j : ℤ) (b : E) :
    ContinuousMap.toLp 2 muT ℂ (fmono j b) =ᵐ[muT] fun θ => fourier j θ • b :=
  (fmono j b).coeFn_toLp (p := 2) (𝕜 := ℂ) muT

lemma inner_toLp_E (f g : C(TT, E)) :
    ⟪ContinuousMap.toLp 2 muT ℂ f, ContinuousMap.toLp 2 muT ℂ g⟫_ℂ
      = ∫ θ, ⟪f θ, g θ⟫_ℂ ∂muT := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) muT, g.coeFn_toLp (p := 2) (𝕜 := ℂ) muT]
    with θ hf hg
  rw [hf, hg]

lemma integral_fourier_mul (i j : ℤ) :
    ∫ θ, fourier j θ * conj (fourier i θ) ∂muT = if i = j then (1 : ℂ) else 0 := by
  have h := orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)) i j
  rw [ContinuousMap.inner_toLp] at h
  exact h

/-- `b ↦ [θ ↦ e^{ijθ} b]` as a linear map `E → L²(𝕋; E)`. -/
def WKl (j : ℤ) : E →ₗ[ℂ] Lp E 2 muT where
  toFun b := ContinuousMap.toLp 2 muT ℂ (fmono j b)
  map_add' a b := by rw [fmono_add]; exact (ContinuousMap.toLp 2 muT ℂ).map_add _ _
  map_smul' c b := by rw [fmono_smul]; exact (ContinuousMap.toLp 2 muT ℂ).map_smul _ _

lemma WKl_apply (j : ℤ) (b : E) : WKl j b = ContinuousMap.toLp 2 muT ℂ (fmono j b) := rfl

lemma inner_WKl (i j : ℤ) (a b : E) :
    ⟪WKl i a, WKl j b⟫_ℂ = if i = j then ⟪a, b⟫_ℂ else 0 := by
  rw [WKl_apply, WKl_apply, inner_toLp_E]
  have e : ∀ θ : TT, ⟪fmono i a θ, fmono j b θ⟫_ℂ
      = (fourier j θ * conj (fourier i θ)) * ⟪a, b⟫_ℂ := fun θ => by
    rw [fmono_apply, fmono_apply, inner_smul_left, inner_smul_right]; ring
  simp only [e]
  rw [integral_mul_const, integral_fourier_mul]
  split_ifs <;> simp

/-- The isometry `E → L²(𝕋; E)`, `b ↦ [θ ↦ e^{ijθ} b]`. -/
def WK (j : ℤ) : E →ₗᵢ[ℂ] Lp E 2 muT :=
  (WKl j).isometryOfInner fun a b => by rw [inner_WKl, if_pos rfl]

lemma WK_apply (j : ℤ) (b : E) : WK j b = ContinuousMap.toLp 2 muT ℂ (fmono j b) := rfl

lemma coeFn_WK (j : ℤ) (b : E) : WK j b =ᵐ[muT] fun θ => fourier j θ • b :=
  coeFn_toLp_fmono j b

lemma orthogonalFamily_WK : OrthogonalFamily ℂ (fun _ : ℤ => E) (WK (E := E)) :=
  fun i j hij a b => by
    show ⟪WKl i a, WKl j b⟫_ℂ = 0
    rw [inner_WKl, if_neg hij]

/-- The vector-valued Fourier series `(f_j)_j ↦ Σ_j e^{ijθ} f_j`, `ℓ²(ℤ; E) → L²(𝕋; E)`. -/
def FL : lp (fun _ : ℤ => E) 2 →ₗᵢ[ℂ] Lp E 2 muT := orthogonalFamily_WK.linearIsometry

lemma hasSum_FL (f : lp (fun _ : ℤ => E) 2) : HasSum (fun j : ℤ => WK j (f j)) (FL f) :=
  orthogonalFamily_WK.hasSum_linearIsometry f

lemma FL_single (j : ℤ) (b : E) : FL (lp.single 2 j b) = WK j b :=
  orthogonalFamily_WK.linearIsometry_apply_single b

lemma FL_sum_single (s : Finset ℤ) (b : ℤ → E) :
    FL (∑ j ∈ s, lp.single 2 j (b j)) = ContinuousMap.toLp 2 muT ℂ (∑ j ∈ s, fmono j (b j)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => FL_single j (b j)

/-! ### The Fourier series is onto -/

/-- `u ↦ u · c`, `L²(𝕋) → L²(𝕋; E)`. -/
def tensR (c : E) : Lp ℂ 2 muT →L[ℂ] Lp E 2 muT :=
  (ContinuousLinearMap.toSpanSingleton ℂ c).compLpL 2 muT

lemma coeFn_tensR (c : E) (u : Lp ℂ 2 muT) : tensR c u =ᵐ[muT] fun θ => u θ • c := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := muT) (p := 2)
      (ContinuousLinearMap.toSpanSingleton ℂ c) u] with θ h1
  rw [tensR, h1, ContinuousLinearMap.toSpanSingleton_apply]

lemma tensR_fourier (c : E) (j : ℤ) : tensR c (fourierLp 2 j) = WK j c := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensR c (fourierLp 2 j), coeFn_fourierLp (T := 2 * Real.pi) 2 j,
    coeFn_WK j c] with θ h1 h2 h3
  rw [h1, h2, h3]

lemma tensR_indicator (c : E) {s : Set TT} (hs : MeasurableSet s) (hμs : muT s ≠ ∞) :
    tensR c (indicatorConstLp 2 hs hμs (1 : ℂ)) = indicatorConstLp 2 hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tensR c (indicatorConstLp 2 hs hμs (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c)] with θ h1 h2 h3
  rw [h1, h2, h3]
  by_cases hθ : θ ∈ s
  · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, one_smul]
  · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, zero_smul]

lemma isClosed_range_FL :
    IsClosed ((LinearMap.range (FL (E := E)).toLinearMap : Submodule ℂ (Lp E 2 muT)) :
      Set (Lp E 2 muT)) :=
  (FL (E := E)).isometry.isUniformInducing.isComplete_range.isClosed

lemma tensR_mem_range (c : E) (u : Lp ℂ 2 muT) :
    tensR c u ∈ LinearMap.range (FL (E := E)).toLinearMap := by
  let S' : Submodule ℂ (Lp ℂ 2 muT) :=
    (LinearMap.range (FL (E := E)).toLinearMap).comap (tensR c).toLinearMap
  have hS' : IsClosed (S' : Set (Lp ℂ 2 muT)) := isClosed_range_FL.preimage (tensR c).continuous
  have hsp : Submodule.span ℂ (Set.range (fourierLp (T := 2 * Real.pi) 2)) ≤ S' := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show tensR c (fourierLp 2 j) ∈ LinearMap.range (FL (E := E)).toLinearMap
    rw [tensR_fourier]
    exact ⟨lp.single 2 j c, FL_single j c⟩
  have h : (Submodule.span ℂ (Set.range (fourierLp (T := 2 * Real.pi) 2))).topologicalClosure
      ≤ S' := Submodule.topologicalClosure_minimal _ hsp hS'
  rw [span_fourierLp_closure_eq_top (by norm_num)] at h
  exact h Submodule.mem_top

/-- **The vector-valued Fourier series is onto** `L²(𝕋; E)`. -/
theorem FL_surjective : Function.Surjective (FL (E := E)) := by
  intro g
  refine Lp.induction (p := 2) (μ := muT) (by norm_num)
    (motive := fun g => g ∈ LinearMap.range (FL (E := E)).toLinearMap) ?_ ?_ ?_ g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst, ← tensR_indicator c hs hμs.ne]
    exact tensR_mem_range c _
  · intro f g hf hg _ h1 h2
    exact Submodule.add_mem _ h1 h2
  · exact isClosed_range_FL

/-- The vector-valued Fourier series as a unitary `ℓ²(ℤ; E) ≃ L²(𝕋; E)`. -/
def FLe : lp (fun _ : ℤ => E) 2 ≃ₗᵢ[ℂ] Lp E 2 muT :=
  LinearIsometryEquiv.ofSurjective FL FL_surjective

lemma FLe_apply (f : lp (fun _ : ℤ => E) 2) : FLe f = FL f := rfl

/-! ### Multiplication by `e^{inθ}` -/

lemma memLp_fourier_smul (n : ℤ) (g : Lp E 2 muT) :
    MemLp (fun θ => fourier n θ • g θ) 2 muT :=
  (Lp.memLp g).of_le
    ((fourier n).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
    (ae_of_all _ fun θ => by rw [norm_smul, norm_fourier_apply, one_mul])

/-- Multiplication by `e^{inθ}` on `L²(𝕋; E)`. -/
def mulF (n : ℤ) : Lp E 2 muT →ₗᵢ[ℂ] Lp E 2 muT where
  toFun g := (memLp_fourier_smul n g).toLp _
  map_add' g h := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add g h] with θ hθ
    rw [hθ]
    simp only [Pi.add_apply, smul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c g] with θ hθ
    rw [hθ]
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _
  norm_map' g := by
    show ‖(memLp_fourier_smul n g).toLp _‖ = ‖g‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (memLp_fourier_smul n g).aestronglyMeasurable
      (Lp.aestronglyMeasurable g) (ae_of_all _ fun θ => by rw [norm_smul, norm_fourier_apply, one_mul])

lemma coeFn_mulF (n : ℤ) (g : Lp E 2 muT) :
    mulF n g =ᵐ[muT] fun θ => fourier n θ • g θ :=
  MemLp.coeFn_toLp (memLp_fourier_smul n g)

lemma mulF_WK (n j : ℤ) (b : E) : mulF n (WK j b) = WK (j + n) b := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulF n (WK j b), coeFn_WK j b, coeFn_WK (j + n) b] with θ h1 h2 h3
  rw [h1, h2, h3, fourier_add, smul_smul, mul_comm]

/-- The index shift becomes multiplication by `e^{inθ}`. -/
lemma FL_shift (n : ℤ) (f g : lp (fun _ : ℤ => E) 2) (h : ∀ j : ℤ, g j = f (j - n)) :
    FL g = mulF n (FL f) := by
  have h1 := (hasSum_FL f).mapL (mulF (E := E) n).toContinuousLinearMap
  have h2 := hasSum_FL g
  simp only [h] at h2
  have h3 := (Equiv.hasSum_iff (Equiv.addRight n)).2 h2
  have e : ((fun j : ℤ => WK j (f (j - n))) ∘ (Equiv.addRight n))
      = fun j : ℤ => (mulF (E := E) n).toContinuousLinearMap (WK j (f j)) := by
    funext j
    show WK (j + n) (f (j + n - n)) = mulF n (WK j (f j))
    rw [mulF_WK, add_sub_cancel_right]
  rw [e] at h3
  exact h3.unique h1

/-! ### Scalar products with a fixed vector -/

lemma inner_compLpL_WK (a : E) (j : ℤ) (b : E) :
    (innerSL ℂ a).compLpL 2 muT (WK j b) = ⟪a, b⟫_ℂ • fourierLp (T := 2 * Real.pi) 2 j := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := muT) (p := 2) (innerSL ℂ a) (WK j b),
    coeFn_WK j b, Lp.coeFn_smul ⟪a, b⟫_ℂ (fourierLp (T := 2 * Real.pi) 2 j),
    coeFn_fourierLp (T := 2 * Real.pi) 2 j] with θ h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4, h2, innerSL_apply_apply, inner_smul_right, smul_eq_mul, mul_comm]

/-- `⟨a, (FL f)(θ)⟩ = Σ_m e^{-imθ} ⟨a, f_{-m}⟩` in `L²(𝕋)`. -/
lemma hasSum_inner_FL (a : E) (f : lp (fun _ : ℤ => E) 2) :
    HasSum (fun m : ℤ => ⟪a, f (-m)⟫_ℂ • fourierLp (T := 2 * Real.pi) 2 (-m))
      ((innerSL ℂ a).compLpL 2 muT (FL f)) := by
  have h1 := (hasSum_FL f).mapL ((innerSL ℂ a).compLpL 2 muT)
  have e : (fun j : ℤ => (innerSL ℂ a).compLpL 2 muT (WK j (f j)))
      = fun j : ℤ => ⟪a, f j⟫_ℂ • fourierLp (T := 2 * Real.pi) 2 j :=
    funext fun j => inner_compLpL_WK a j (f j)
  rw [e] at h1
  have h3 : HasSum ((fun j : ℤ => ⟪a, f j⟫_ℂ • fourierLp (T := 2 * Real.pi) 2 j) ∘ (Equiv.neg ℤ))
      ((innerSL ℂ a).compLpL 2 muT (FL f)) := (Equiv.hasSum_iff (Equiv.neg ℤ)).2 h1
  exact h3

end Generic

/-! ### The unitary `ℋ₀ → L²(𝕋; 𝒦_f)` -/

/-- **The fibre map** `B ↦ (k ↦ B[k])` **as a unitary** `ℋ₀ → L²(𝕋, dk/2π; 𝒦_f)`
(sec:fibers). -/
def fibL2 : (H0 : Submodule ℂ (Hs d)) ≃ₗᵢ[ℂ] Lp (Kf d) 2 muT :=
  (fibEquiv (d := d)).trans (FLe (E := Kf d))

lemma fibL2_apply (B : (H0 : Submodule ℂ (Hs d))) : fibL2 B = FL (fibEquiv B) := rfl

lemma PhiK_single (j : ℤ) (b : Kf d) : PhiK (lp.single 2 j b) = Sh j (b : Hs d) :=
  orthogonalFamily_VK.linearIsometry_apply_single b

lemma fibEquiv_local {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    fibEquiv (⟨B, h0⟩ : (H0 : Submodule ℂ (Hs d)))
      = ∑ j ∈ Finset.Ico a (a + n), lp.single 2 j (⟨comp j B, comp_mem j B⟩ : Kf d) := by
  apply (fibEquiv (d := d)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [fibEquiv_symm_apply, map_sum]
  show B = _
  conv_lhs => rw [local_decomp hB h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (PhiK_single (d := d) j ⟨comp j B, comp_mem j B⟩).symm

/-- The fibre function `k ↦ B[k]` of a local vector, as a continuous function on the circle. -/
def fibC (a : ℤ) (n : ℕ) (B : Hs d) : C(TT, Kf d) :=
  ∑ j ∈ Finset.Ico a (a + n), fmono j (⟨comp j B, comp_mem j B⟩ : Kf d)

lemma fibC_coe {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (k : ℝ) :
    fibC a n B (k : TT) = fibK k B := by
  refine Subtype.ext ?_
  rw [coe_fibK, fib_eq_sum k hB, fibC, ContinuousMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fmono_apply, fourier_coe_eq_ph]
  rfl

/-- For local `B ∈ ℋ₀`, `fibL2 B` is the class of the continuous function `k ↦ B[k]`. -/
theorem fibL2_local {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    fibL2 (⟨B, h0⟩ : (H0 : Submodule ℂ (Hs d))) = ContinuousMap.toLp 2 muT ℂ (fibC a n B) := by
  rw [fibL2_apply, fibEquiv_local hB h0]
  exact FL_sum_single _ _

theorem fibL2_local_ae {a : ℤ} {n : ℕ} {B : Hs d} (hB : B ∈ HL (Iv a n)) (h0 : B ∈ H0) :
    fibL2 (⟨B, h0⟩ : (H0 : Submodule ℂ (Hs d))) =ᵐ[muT] fibC a n B := by
  rw [fibL2_local hB h0]
  exact (fibC a n B).coeFn_toLp (p := 2) (𝕜 := ℂ) muT

/-- **Plancherel, polarized, on all of `ℋ₀`**: `∫ ⟨A[k], B[k]⟩ dk/2π = ⟨A, B⟩`. -/
theorem integral_inner_fibL2 (A B : (H0 : Submodule ℂ (Hs d))) :
    ∫ θ, ⟪fibL2 A θ, fibL2 B θ⟫_ℂ ∂muT = ⟪(A : Hs d), (B : Hs d)⟫_ℂ := by
  rw [← MeasureTheory.L2.inner_def, (fibL2 (d := d)).inner_map_map]
  rfl

/-- **Plancherel on all of `ℋ₀`**: `∫ ‖B[k]‖² dk/2π = ‖B‖²`. -/
theorem integral_norm_sq_fibL2 (B : (H0 : Submodule ℂ (Hs d))) :
    ∫ θ, ‖fibL2 B θ‖ ^ 2 ∂muT = ‖(B : Hs d)‖ ^ 2 := by
  have h := integral_inner_fibL2 B B
  simp only [inner_self_ofReal] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- **`𝖲^n` becomes multiplication by `e^{ikn}`** (sec:fibers). -/
theorem fibL2_Sh (n : ℤ) (B : (H0 : Submodule ℂ (Hs d))) :
    fibL2 (⟨Sh n (B : Hs d), Sh_mem_H0 n B.2⟩ : (H0 : Submodule ℂ (Hs d)))
      = mulF n (fibL2 B) := by
  rw [fibL2_apply, fibL2_apply]
  exact FL_shift n _ _ fun j => fibEquiv_Sh n B j

/-- **eq:fiber-anchored**: for `A ∈ 𝒦_f` and every `C ∈ ℋ₀`,
`⟨A, C[k]⟩ = Σ_m e^{-ikm} ⟨A, 𝖲^m C⟩` in `L²(𝕋)` (the series is the Fourier series of the left
side). -/
theorem fiber_anchored_L2 (A : Kf d) (C : (H0 : Submodule ℂ (Hs d))) :
    HasSum (fun m : ℤ => ⟪(A : Hs d), Sh m (C : Hs d)⟫_ℂ • fourierLp (T := 2 * Real.pi) 2 (-m))
      ((innerSL ℂ A).compLpL 2 muT (fibL2 C)) := by
  have h := hasSum_inner_FL A (fibEquiv C)
  rw [fibL2_apply]
  convert h using 1
  funext m
  rw [inner_Kf_Sh_eq A.2, ← fibEquiv_apply C (-m)]
  rfl

end Kpz.Fibre
