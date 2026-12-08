import Kpz.Inputs.Spectral
import Kpz.Setting.Analytic

/-!
# The generator of a strongly continuous unitary group

For a strongly continuous one-parameter unitary group `V t = e^{itA}` on a complex Hilbert space
(`Kpz.Inputs.UGroup`), the generator `A` is described by its graph:

* `IsGen V x y`: `x ∈ D(A)` and `A x = y`, i.e. `t ↦ V t x` has the derivative `i y` at `0`;
  it is linear and unique (`IsGen.unique`), `IsGen.hasDerivAt`: `d/dt V t x = V t (i y)`,
  `IsGen.map`: `D(A)` is invariant under `V s`.
* `IsGen.inner_eq`: `A` is symmetric; `IsGen.of_inner`: if `D(A)` is dense, every `(u, w)` with
  `⟨y, u⟩ = ⟨x, w⟩` for all `(x, y)` in the graph is in the graph (`A^* ⊆ A`);
  `IsGen.of_tendsto`: the graph is closed.
* `IsGen.exists_approx`: a dense subspace `D ⊆ D(A)`, invariant under `A`, consisting of analytic
  vectors with a common radius, `V t x = Σ_n (it)^n A^n x/n!`, is a core: every point of the
  graph is a limit of points of the graph over `D`.
* `isGen_of_series`: such a series gives the derivative at `0`.
* `genP V`: the generator as a partially defined linear map, and `isSelfAdjoint_genP`: it is
  self-adjoint when its domain is dense (one half of Stone's theorem).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

open Kpz.Inputs (UGroup)
open Kpz.Setting (ec norm_ec)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `x ∈ D(A)` and `A x = y` for the generator `A` of `V` (`V t = e^{itA}`). -/
def IsGen (V : ℝ → E →L[ℂ] E) (x y : E) : Prop :=
  HasDerivAt (fun t => V t x) (Complex.I • y) 0

variable {V : ℝ → E →L[ℂ] E}

/-! ### Linearity and uniqueness -/

theorem IsGen.unique {x y y' : E} (h : IsGen V x y) (h' : IsGen V x y') : y = y' := by
  have := HasDerivAt.unique h h'
  exact smul_right_injective E Complex.I_ne_zero this

theorem IsGen.add {x y x' y' : E} (h : IsGen V x y) (h' : IsGen V x' y') :
    IsGen V (x + x') (y + y') := by
  unfold IsGen at *
  simp_rw [map_add, smul_add]
  exact h.add h'

theorem IsGen.smul {x y : E} (h : IsGen V x y) (c : ℂ) : IsGen V (c • x) (c • y) := by
  unfold IsGen at *
  simp_rw [map_smul]
  rw [smul_comm]
  exact h.const_smul c

theorem IsGen.neg {x y : E} (h : IsGen V x y) : IsGen V (-x) (-y) := by
  have := h.smul (-1); simpa using this

theorem IsGen.sub {x y x' y' : E} (h : IsGen V x y) (h' : IsGen V x' y') :
    IsGen V (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem isGen_zero : IsGen V (0 : E) 0 := by
  unfold IsGen; simp_rw [map_zero, smul_zero]; exact hasDerivAt_const _ _

theorem IsGen.sum {ι : Type*} (s : Finset ι) {x y : ι → E} (h : ∀ i ∈ s, IsGen V (x i) (y i)) :
    IsGen V (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isGen_zero (V := V))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Power series -/

/-- A function given near `0` by the series `Σ_n (it)^n c_n/n!` with `Σ_n s^n ‖c_n‖/n! < ∞` has
the derivative `i c_1` at `0`. -/
theorem hasDerivAt_of_series {f : ℝ → E} {c : ℕ → E} {s : ℝ} (hs : 0 < s)
    (hsum : Summable fun n : ℕ => s ^ n / (n.factorial : ℝ) * ‖c n‖)
    (hser : ∀ t : ℝ, |t| < s → HasSum (fun n : ℕ => ec t n • c n) (f t)) :
    HasDerivAt f (Complex.I • c 1) 0 := by
  set b : ℕ → ℝ := fun n => s ^ n / (n.factorial : ℝ) * ‖c n‖ with hbdef
  have hb0 : ∀ n, 0 ≤ b n := fun n => by rw [hbdef]; positivity
  set S := ∑' n, b n
  have hS0 : 0 ≤ S := tsum_nonneg hb0
  have hf0 : f 0 = c 0 := by
    have := hser 0 (by rw [abs_zero]; exact hs)
    have e : (fun n : ℕ => ec 0 n • c n) = fun n => if n = 0 then c 0 else 0 := by
      funext n; rw [Kpz.Setting.ec_zero]; split_ifs with h <;> simp [h]
    rw [e] at this
    exact this.unique (hasSum_ite_eq 0 (c 0))
  have tail : ∀ t : ℝ, |t| < s → ‖f t - c 0 - (t : ℝ) • (Complex.I • c 1)‖ ≤ (|t| / s) ^ 2 * S := by
    intro t ht
    have h1 := (hasSum_nat_add_iff' 2).mpr (hser t ht)
    have hbk : HasSum (fun n => (|t| / s) ^ 2 * b (n + 2)) ((|t| / s) ^ 2 * ∑' n, b (n + 2)) :=
      (((summable_nat_add_iff 2).mpr hsum).hasSum).mul_left _
    have hle : ∑' n, b (n + 2) ≤ S := by
      have := Summable.sum_add_tsum_nat_add 2 hsum
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range 2) => hb0 i)]
    have e : f t - ∑ i ∈ Finset.range 2, ec t i • c i = f t - c 0 - (t : ℝ) • (Complex.I • c 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [ec, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
        Nat.factorial_one]
      rw [sub_sub, ← Complex.coe_smul, smul_smul, mul_comm]
    rw [← e]
    refine (h1.norm_le_of_bounded hbk fun n => ?_).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [norm_smul, norm_ec, hbdef]
    have hp : |t| ^ (n + 2) ≤ (|t| / s) ^ 2 * s ^ (n + 2) := by
      rw [div_pow, pow_add s, pow_add |t|]
      have e : |t| ^ 2 / s ^ 2 * (s ^ n * s ^ 2) = s ^ n * |t| ^ 2 := by
        have hne : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
        rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht.le n) (by positivity)
    calc |t| ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖c (n + 2)‖
        ≤ (|t| / s) ^ 2 * s ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖c (n + 2)‖ := by gcongr
      _ = (|t| / s) ^ 2 * (s ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖c (n + 2)‖) := by ring
  rw [hasDerivAt_iff_tendsto]
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖t - 0‖⁻¹ * ‖f t - f 0 - (t - 0) • (Complex.I • c 1)‖ ≤ |t| * (S / s ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs] with t ht
    have ht' : |t| < s := by simpa [Real.dist_eq] using ht
    rw [hf0, sub_zero, Real.norm_eq_abs]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have hpos : 0 < |t| := abs_pos.mpr ht0
      calc |t|⁻¹ * ‖f t - c 0 - t • (Complex.I • c 1)‖
          ≤ |t|⁻¹ * ((|t| / s) ^ 2 * S) :=
            mul_le_mul_of_nonneg_left (tail t ht') (inv_nonneg.mpr hpos.le)
        _ = |t| * (S / s ^ 2) := by
            have h1 := hpos.ne'
            have h2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
            field_simp
  refine squeeze_zero' (Eventually.of_forall fun t => by positivity) hb ?_
  have : Tendsto (fun t : ℝ => |t| * (S / s ^ 2)) (𝓝 0) (𝓝 (|(0 : ℝ)| * (S / s ^ 2))) :=
    (continuous_abs.mul continuous_const).tendsto 0
  simpa using this

/-- `isGen` form of `hasDerivAt_of_series`. -/
theorem isGen_of_series {x : E} {c : ℕ → E} {s : ℝ} (hs : 0 < s)
    (hsum : Summable fun n : ℕ => s ^ n / (n.factorial : ℝ) * ‖c n‖)
    (hser : ∀ t : ℝ, |t| < s → HasSum (fun n : ℕ => ec t n • c n) (V t x)) :
    IsGen V x (c 1) :=
  hasDerivAt_of_series hs hsum hser

/-! ### The generator as a partially defined operator -/

/-- The domain of the generator. -/
def genDom (V : ℝ → E →L[ℂ] E) : Submodule ℂ E where
  carrier := {x | ∃ y, IsGen V x y}
  add_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨_, hy.add hy'⟩
  zero_mem' := ⟨0, isGen_zero⟩
  smul_mem' := fun c _ ⟨y, hy⟩ => ⟨_, hy.smul c⟩

lemma mem_genDom {x : E} : x ∈ genDom V ↔ ∃ y, IsGen V x y := Iff.rfl

/-- **The generator** `A` of `V` (`V t = e^{itA}`), as a partially defined linear map. -/
def genP (V : ℝ → E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := genDom V
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x x' => by
        have h := Classical.choose_spec x.2
        have h' := Classical.choose_spec x'.2
        exact (Classical.choose_spec (x + x').2).unique (h.add h')
      map_smul' := fun c x => by
        have h := Classical.choose_spec x.2
        exact (Classical.choose_spec (c • x).2).unique (h.smul c) }

lemma isGen_genP (x : genDom V) : IsGen V (x : E) (genP V x) := Classical.choose_spec x.2

lemma genP_apply {x y : E} (h : IsGen V x y) : genP V ⟨x, ⟨y, h⟩⟩ = y :=
  (isGen_genP (V := V) ⟨x, ⟨y, h⟩⟩).unique h

/-! ### The group and the generator -/

lemma inner_eq_zero_of_dense {S : Set E} (hS : Dense S) {z : E} (h : ∀ x ∈ S, ⟪x, z⟫_ℂ = 0) :
    z = 0 := by
  have hc : IsClosed {x : E | ⟪x, z⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : closure S ⊆ {x : E | ⟪x, z⟫_ℂ = 0} := closure_minimal h hc
  have : ⟪z, z⟫_ℂ = 0 := hsub (hS.closure_eq ▸ Set.mem_univ z)
  exact inner_self_eq_zero.1 this

section Group

variable (hV : UGroup V)
include hV

lemma ugroup_comm (s t : ℝ) (x : E) : V s (V t x) = V t (V s x) := by
  rw [← ContinuousLinearMap.mul_apply, ← hV.add, add_comm, hV.add, ContinuousLinearMap.mul_apply]

lemma ugroup_inner (t : ℝ) (x y : E) : ⟪V t x, V t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hV.adj, ← ContinuousLinearMap.mul_apply,
    ← hV.add, neg_add_cancel, hV.zero, ContinuousLinearMap.one_apply]

lemma ugroup_norm (t : ℝ) (x : E) : ‖V t x‖ = ‖x‖ := by
  have h := ugroup_inner hV t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖V t x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma ugroup_inner_left (t : ℝ) (x y : E) : ⟪V t x, y⟫_ℂ = ⟪x, V (-t) y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hV.adj]

lemma ugroup_neg_apply (t : ℝ) (x : E) : V (-t) (V t x) = x := by
  rw [← ContinuousLinearMap.mul_apply, ← hV.add, neg_add_cancel, hV.zero,
    ContinuousLinearMap.one_apply]

/-- `d/dt V t x = V t (i A x)`. -/
theorem IsGen.hasDerivAt {x y : E} (h : IsGen V x y) (t : ℝ) :
    HasDerivAt (fun s => V s x) (V t (Complex.I • y)) t := by
  have e : (fun s => V s x) = fun s => V t (V (s - t) x) := by
    funext s
    rw [← ContinuousLinearMap.mul_apply, ← hV.add]; congr 2; ring
  have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h2 : HasDerivAt (fun s => V (s - t) x) (Complex.I • y) t := by
    have := HasDerivAt.scomp_of_eq t (show HasDerivAt (fun s => V s x) (Complex.I • y) 0 from h) h1
      (by ring)
    simpa [Function.comp_def, one_smul] using this
  rw [e]
  exact ((V t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2

/-- `D(A)` is invariant under the group. -/
theorem IsGen.map {x y : E} (h : IsGen V x y) (s : ℝ) : IsGen V (V s x) (V s y) := by
  unfold IsGen
  have e : (fun t => V t (V s x)) = fun t => V s (V t x) := by
    funext t; exact ugroup_comm hV t s x
  rw [e, ← map_smul]
  exact ((V s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h

/-- `t ↦ V t x` is constant iff `A x = 0`. -/
theorem isGen_zero_iff (x : E) : IsGen V x 0 ↔ ∀ t, V t x = x := by
  constructor
  · intro h t
    have hd : ∀ s, HasDerivAt (fun s => V s x) 0 s := fun s => by
      have := h.hasDerivAt hV s; rwa [smul_zero, map_zero] at this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [this, hV.zero, ContinuousLinearMap.one_apply]
  · intro h
    unfold IsGen
    simp_rw [h, smul_zero]
    exact hasDerivAt_const _ _

/-- **The generator is symmetric.** -/
theorem IsGen.inner_eq {x y x' y' : E} (h : IsGen V x y) (h' : IsGen V x' y') :
    ⟪y, x'⟫_ℂ = ⟪x, y'⟫_ℂ := by
  have hd := h.inner ℂ h'
  have hc : (fun t => ⟪V t x, V t x'⟫_ℂ) = fun _ => ⟪x, x'⟫_ℂ := by
    funext t; exact ugroup_inner hV t x x'
  rw [hc] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) ⟪x, x'⟫_ℂ)
  rw [hV.zero, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inner_smul_right,
    inner_smul_left, Complex.conj_I] at h0
  have : Complex.I * (⟪x, y'⟫_ℂ - ⟪y, x'⟫_ℂ) = 0 := by rw [mul_sub]; linear_combination h0
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 Complex.I_ne_zero
  · exact (sub_eq_zero.1 h1).symm

/-- **`A^* ⊆ A`**: for a dense domain, `(u, w)` with `⟨y, u⟩ = ⟨x, w⟩` on the graph is in the
graph. -/
theorem IsGen.of_inner (hD : Dense {x : E | ∃ y, IsGen V x y}) {u w : E}
    (h : ∀ x y, IsGen V x y → ⟪y, u⟫_ℂ = ⟪x, w⟫_ℂ) : IsGen V u w := by
  have hcont : Continuous fun s => V s (Complex.I • w) := hV.cont _
  set F : ℝ → E := fun t => ∫ s in (0 : ℝ)..t, V s (Complex.I • w) with hF
  have key : ∀ t, V t u - u = F t := by
    intro t
    rw [← sub_eq_zero]
    refine inner_eq_zero_of_dense hD fun x ⟨y, hxy⟩ => ?_
    -- `g s = ⟪x, V s u⟫`
    have hg : ∀ s, HasDerivAt (fun s => ⟪x, V s u⟫_ℂ) ⟪x, V s (Complex.I • w)⟫_ℂ s := by
      intro s
      have e : (fun s => ⟪x, V s u⟫_ℂ) = fun s => ⟪V (-s) x, u⟫_ℂ := by
        funext s; rw [ugroup_inner_left hV, neg_neg]
      have h1 : HasDerivAt (fun s => V (-s) x) (-(V (-s) (Complex.I • y))) s := by
        have := (hxy.hasDerivAt hV (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at this; exact this
      have h2 := h1.inner ℂ (hasDerivAt_const s u)
      rw [e]
      convert h2 using 1
      rw [inner_zero_right, zero_add, inner_neg_left]
      simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
      rw [h _ _ (hxy.map hV (-s)), ugroup_inner_left hV, neg_neg]
      ring
    have hgc : Continuous fun s => ⟪x, V s (Complex.I • w)⟫_ℂ := continuous_const.inner hcont
    have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
      (hgc.intervalIntegrable 0 t)
    have e2 : ∫ s in (0 : ℝ)..t, ⟪x, V s (Complex.I • w)⟫_ℂ = ⟪x, F t⟫_ℂ := by
      have := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℂ x)
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      exact this
    rw [hV.zero, ContinuousLinearMap.one_apply] at e1
    rw [inner_sub_right, inner_sub_right, ← e2, e1, sub_self]
  have hderiv : HasDerivAt F (V 0 (Complex.I • w)) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  rw [hV.zero, ContinuousLinearMap.one_apply] at hderiv
  unfold IsGen
  have e : (fun t => V t u) = fun t => u + F t := by
    funext t; rw [← key t]; abel
  rw [e]
  exact hderiv.const_add u

/-- **The graph of the generator is closed.** -/
theorem IsGen.of_tendsto (hD : Dense {x : E | ∃ y, IsGen V x y}) {x y : ℕ → E} {u w : E}
    (hxy : ∀ n, IsGen V (x n) (y n)) (hx : Tendsto x atTop (𝓝 u))
    (hy : Tendsto y atTop (𝓝 w)) : IsGen V u w := by
  refine IsGen.of_inner hV hD fun x' y' h' => ?_
  have h1 : Tendsto (fun n => ⟪y', x n⟫_ℂ) atTop (𝓝 ⟪y', u⟫_ℂ) :=
    tendsto_const_nhds.inner hx
  have h2 : Tendsto (fun n => ⟪x', y n⟫_ℂ) atTop (𝓝 ⟪x', w⟫_ℂ) :=
    tendsto_const_nhds.inner hy
  have e : (fun n => ⟪y', x n⟫_ℂ) = fun n => ⟪x', y n⟫_ℂ := by
    funext n; exact h'.inner_eq hV (hxy n)
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-- `‖(A + i)x‖² = ‖Ax‖² + ‖x‖²` on the graph. -/
lemma IsGen.norm_add_I_sq {x y : E} (h : IsGen V x y) :
    ‖y + Complex.I • x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  have hs := h.inner_eq hV h
  have hr : (⟪y, x⟫_ℂ).im = 0 := by
    have : ⟪x, y⟫_ℂ = conj ⟪y, x⟫_ℂ := (inner_conj_symm x y).symm
    rw [this] at hs
    have := congrArg Complex.im hs
    rw [Complex.conj_im] at this; linarith
  rw [@norm_add_sq ℂ, norm_smul, Complex.norm_I, one_mul, inner_smul_right]
  have : (Complex.I * ⟪y, x⟫_ℂ).re = 0 := by simp [hr]
  rw [RCLike.re_to_complex, this]; ring

/-- **Analytic vectors form a core.** -/
theorem IsGen.exists_approx (D : Submodule ℂ E) (hD : Dense (D : Set E)) (T : D →ₗ[ℂ] D)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hser : ∀ (x : D) (t : ℝ), |t| < t₀ →
      HasSum (fun n : ℕ => ec t n • (((T ^ n) x : D) : E)) (V t (x : E)))
    (hgen : ∀ x : D, IsGen V (x : E) ((T x : D) : E)) {u w : E} (h : IsGen V u w) :
    ∃ x : ℕ → D, Tendsto (fun n => (x n : E)) atTop (𝓝 u) ∧
      Tendsto (fun n => ((T (x n) : D) : E)) atTop (𝓝 w) := by
  -- the range of `T + i` is dense
  set S : Submodule ℂ E := Submodule.map (D.subtype ∘ₗ (T + Complex.I • LinearMap.id)) ⊤
  have hperp : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h1 : ∀ x : D, ⟪((T x : D) : E), z⟫_ℂ = Complex.I * ⟪(x : E), z⟫_ℂ := by
      intro x
      have : ⟪((T x : D) : E) + Complex.I • (x : E), z⟫_ℂ = 0 := by
        have := (Submodule.mem_orthogonal' S z).1 hz _ ⟨x, trivial, rfl⟩
        rw [inner_eq_zero_symm] at this
        exact this
      rw [inner_add_left, inner_smul_left, Complex.conj_I] at this
      linear_combination this
    have hpow : ∀ (n : ℕ) (x : D), ⟪z, (((T ^ n) x : D) : E)⟫_ℂ = (-Complex.I) ^ n * ⟪z, (x : E)⟫_ℂ := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have e2 : ⟪z, ((T x : D) : E)⟫_ℂ = -Complex.I * ⟪z, (x : E)⟫_ℂ := by
          rw [← inner_conj_symm, h1, map_mul, Complex.conj_I, inner_conj_symm]
        rw [Kpz.Setting.pow_succ_apply', ih, e2, pow_succ]; ring
    have hexp : ∀ x : D, ∀ t : ℝ, |t| < t₀ →
        ⟪V (-t) z, (x : E)⟫_ℂ = (Real.exp t : ℂ) * ⟪z, (x : E)⟫_ℂ := by
      intro x t ht
      have hs := (hser x t ht).mapL (innerSL ℂ z)
      simp only [innerSL_apply_apply, inner_smul_right, hpow] at hs
      have hs2 : HasSum (fun n : ℕ => ((t : ℂ) ^ n / (n.factorial : ℂ)) * ⟪z, (x : E)⟫_ℂ)
          ((Real.exp t : ℂ) * ⟪z, (x : E)⟫_ℂ) := by
        have := (NormedSpace.expSeries_div_hasSum_exp (t : ℂ)).mul_right ⟪z, (x : E)⟫_ℂ
        rwa [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at this
      have e : (fun n : ℕ => ec t n * ((-Complex.I) ^ n * ⟪z, (x : E)⟫_ℂ)) =
          fun n : ℕ => ((t : ℂ) ^ n / (n.factorial : ℂ)) * ⟪z, (x : E)⟫_ℂ := by
        funext n
        unfold ec
        rw [mul_pow, ← mul_assoc, div_mul_eq_mul_div, mul_comm (Complex.I ^ n), mul_assoc,
          ← mul_pow, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
          one_pow, mul_one]
      rw [e] at hs
      rw [ugroup_inner_left hV, neg_neg]
      exact hs.unique hs2
    have t1 : 0 < t₀ / 2 := by positivity
    have ht1 : |t₀ / 2| < t₀ := by rw [abs_of_pos t1]; linarith
    have hfix : V (-(t₀ / 2)) z = (Real.exp (t₀ / 2) : ℂ) • z := by
      rw [← sub_eq_zero]
      refine inner_eq_zero_of_dense hD fun x hx => ?_
      rw [← inner_conj_symm, inner_sub_left, hexp ⟨x, hx⟩ _ ht1, inner_smul_left,
        Complex.conj_ofReal, sub_self, map_zero]
    have hn := congrArg norm hfix
    rw [ugroup_norm hV, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hn
    have h1 : 1 < Real.exp (t₀ / 2) := by
      have := Real.add_one_lt_exp (ne_of_gt t1); linarith
    have : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.1 this
  have hdense : Dense (S : Set E) := by
    have := Submodule.topologicalClosure_eq_top_iff.2 hperp
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at this
    exact this
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense.closure_eq ▸
    Set.mem_univ (w + Complex.I • u))
  choose x hx using fun n => (hs n)
  have hxe : ∀ n, s n = ((T (x n) : D) : E) + Complex.I • (x n : E) := by
    intro n
    obtain ⟨_, hx2⟩ := hx n
    rw [← hx2]; simp
  have hg : ∀ n, IsGen V ((x n : E) - u) (((T (x n) : D) : E) - w) :=
    fun n => (hgen (x n)).sub h
  have hb : ∀ n, ‖(x n : E) - u‖ ≤ ‖s n - (w + Complex.I • u)‖ ∧
      ‖((T (x n) : D) : E) - w‖ ≤ ‖s n - (w + Complex.I • u)‖ := by
    intro n
    have e : s n - (w + Complex.I • u) =
        (((T (x n) : D) : E) - w) + Complex.I • ((x n : E) - u) := by
      rw [hxe, smul_sub]; abel
    have hsq := (hg n).norm_add_I_sq hV
    rw [← e] at hsq
    constructor
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hsq]; nlinarith [sq_nonneg ‖((T (x n) : D) : E) - w‖]
    · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hsq]; nlinarith [sq_nonneg ‖(x n : E) - u‖]
  have hz : Tendsto (fun n => ‖s n - (w + Complex.I • u)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  refine ⟨x, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hb n).1) hz
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hb n).2) hz

/-- **The generator of a strongly continuous unitary group with dense domain is self-adjoint**
(one half of Stone's theorem). -/
theorem isSelfAdjoint_genP (hD : Dense ((genDom V : Submodule ℂ E) : Set E)) :
    IsSelfAdjoint (genP V) := by
  have hsymm : (genP V).IsFormalAdjoint (genP V) := by
    intro x x'
    exact (isGen_genP x).inner_eq hV (isGen_genP x')
  have hle : genP V ≤ (genP V).adjoint := hsymm.le_adjoint hD
  have hge : (genP V).adjoint ≤ genP V := by
    have hmem : ∀ y : (genP V).adjoint.domain, IsGen V (y : E) ((genP V).adjoint y) := by
      intro y
      refine IsGen.of_inner hV hD fun x x' hxx' => ?_
      have := LinearPMap.adjoint_isFormalAdjoint hD y ⟨x, ⟨x', hxx'⟩⟩
      rw [genP_apply hxx'] at this
      rw [← inner_conj_symm x' (y : E), ← this]
      exact inner_conj_symm _ _
    refine ⟨fun y hy => ⟨_, hmem ⟨y, hy⟩⟩, fun y y' hyy' => ?_⟩
    have h1 := hmem y
    rw [hyy'] at h1
    exact ((isGen_genP y').unique h1).symm
  exact le_antisymm hge hle

end Group

end Kpz.Singlet
