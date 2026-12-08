import Kpz.Singlet.AnchoredHidden

/-!
# The Euler limit (lem:euler)

Let `K(k)` be the fibre generators of lem:anchored, `K' = i(K_+ - K_-)`, `P` the orthogonal
projection onto `ker K(0)` and `V_E = P K' P` (eq:VE). This file proves lem:euler:
for `ψ ∈ Ran P` and `ξ ∈ ℝ`, `e^{iLK(ξ/L)} ψ → e^{iξV_E} ψ` as `L → ∞` (`euler_limit`).

The argument is an averaging argument on an abstract Hilbert space (`tendsto_euler_abstract`):
`U_0` is a unitary group with generator `T`, the groups `W_L` have generators `T + B_L` on
`D(T)` with `‖L B_L - A‖ = O(1/L)`. Along `χ(σ) = e^{iσV}ψ` with `V = PAP` the defect of the
equation `d/dσ x = iL(T + B_L)x` is `-i(1-P)Aχ(σ) + O(1/L)`; since `ker T^⊥` is the closure of
the range of `T`, a corrector `L^{-1}c(σ)` with `Tc(σ) ≈ -(1-P)Aχ(σ)` makes the defect small, and
the mean value inequality for `σ ↦ W_L(-Lσ)(χ(σ) + L^{-1}c(σ))` gives the limit.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Inputs
open scoped InnerProductSpace ComplexConjugate Nat

namespace Kpz.Singlet

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {V : ℝ → E →L[ℂ] E}

/-- Product rule for a unitary group and a path in the domain of its generator:
`d/dσ V(cσ) x(σ) = V(cs) (x'(s) + i c A x(s))`. -/
theorem IsGen.hasDerivAt_apply (hV : UGroup V) {x : ℝ → E} {x' y : E} {s : ℝ} (c : ℝ)
    (hx : HasDerivAt x x' s) (hy : IsGen V (x s) y) :
    HasDerivAt (fun σ => V (c * σ) (x σ)) (V (c * s) (x' + ((c : ℂ) * Complex.I) • y)) s := by
  set x0 := x s
  have hG : HasDerivAt (fun σ => V (c * σ) x0) (V (c * s) (((c : ℂ) * Complex.I) • y)) s := by
    have h1 : HasDerivAt (fun σ : ℝ => c * σ) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h2 := (hy.hasDerivAt hV (c * s)).scomp s h1
    have e : V (c * s) (((c : ℂ) * Complex.I) • y) = c • V (c * s) (Complex.I • y) := by
      rw [mul_smul, map_smul, Complex.coe_smul]
    rw [e]
    exact h2
  rw [hasDerivAt_iff_tendsto_slope] at hx hG ⊢
  have e : ∀ σ, slope (fun σ => V (c * σ) (x σ)) s σ =
      V (c * σ) (slope x s σ) + slope (fun σ => V (c * σ) x0) s σ := by
    intro σ
    simp only [slope_def_module]
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← smul_add]
    congr 1
    abel
  rw [show slope (fun σ => V (c * σ) (x σ)) s = fun σ =>
      V (c * σ) (slope x s σ) + slope (fun σ => V (c * σ) x0) s σ from funext e]
  rw [map_add]
  refine Tendsto.add ?_ hG
  have hc : Tendsto (fun σ => V (c * σ) x') (𝓝[≠] s) (𝓝 (V (c * s) x')) :=
    (((hV.cont x').comp (continuous_const.mul continuous_id)).tendsto s).mono_left
      nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx hc ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun σ => ?_) (by simpa using hx.add hc)
  calc ‖V (c * σ) (slope x s σ) - V (c * s) x'‖
      = ‖V (c * σ) (slope x s σ - x') + (V (c * σ) x' - V (c * s) x')‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖V (c * σ) (slope x s σ - x')‖ + ‖V (c * σ) x' - V (c * s) x'‖ := norm_add_le _ _
    _ = ‖slope x s σ - x'‖ + ‖V (c * σ) x' - V (c * s) x'‖ := by rw [ugroup_norm hV]

/-- Mean value estimate along a path in the domain of the generator `A` of `V`:
`‖V(-L) x(1) - x(0)‖ ≤ sup_{[0,1]} ‖x' - iL A x‖`. -/
theorem norm_ugroup_sub_le (hV : UGroup V) (L : ℝ) {x x' y : ℝ → E} {ε : ℝ}
    (hx : ∀ σ, HasDerivAt x (x' σ) σ) (hy : ∀ σ, IsGen V (x σ) (y σ))
    (hb : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖x' σ - ((L : ℂ) * Complex.I) • y σ‖ ≤ ε) :
    ‖V (-L) (x 1) - x 0‖ ≤ ε := by
  have hd : ∀ σ, HasDerivAt (fun σ => V (-L * σ) (x σ))
      (V (-L * σ) (x' σ + (((-L : ℝ) : ℂ) * Complex.I) • y σ)) σ :=
    fun σ => IsGen.hasDerivAt_apply hV (-L) (hx σ) (hy σ)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun σ => V (-L * σ) (x σ))
    (C := ε) (fun σ _ => (hd σ).hasDerivWithinAt) (fun σ hσ => by
      rw [ugroup_norm hV]
      have := hb σ (Set.Ico_subset_Icc_self hσ)
      convert this using 2
      push_cast
      rw [neg_mul, neg_smul, sub_eq_add_neg])
  simpa [hV.zero] using h

/-- The orthogonal complement of the fixed vectors lies in the closure of the range of the
generator. -/
theorem exists_isGen_near (hV : UGroup V) (hD : Dense {x : E | ∃ y, IsGen V x y})
    (S : Submodule ℂ E) (hS : ∀ x, x ∈ S ↔ ∀ t, V t x = x) {z : E} (hz : z ∈ Sᗮ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ x y, IsGen V x y ∧ ‖z - y‖ < δ := by
  let R : Submodule ℂ E := LinearMap.range (genP V).toFun
  have hR : Rᗮ ≤ S := by
    intro w hw
    rw [hS, ← isGen_zero_iff hV]
    refine IsGen.of_inner hV hD fun x y hxy => ?_
    rw [inner_zero_right]
    have hy : y ∈ R := ⟨⟨x, y, hxy⟩, genP_apply hxy⟩
    exact (Submodule.mem_orthogonal R w).1 hw y hy
  have hz' : z ∈ R.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hR hz
  have hz'' : z ∈ closure (R : Set E) := by
    rw [← Submodule.topologicalClosure_coe]; exact hz'
  obtain ⟨y, hyR, hy⟩ := Metric.mem_closure_iff.1 hz'' δ hδ
  obtain ⟨⟨x, hx⟩, rfl⟩ := hyR
  exact ⟨x, _, isGen_genP ⟨x, hx⟩, by rwa [dist_eq_norm] at hy⟩

/-- `e^{isA}` for a bounded operator `A`. -/
def expOp (A : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := NormedSpace.exp (s • (Complex.I • A))

lemma expOp_zero (A : E →L[ℂ] E) : expOp A 0 = 1 := by
  simp [expOp]

lemma expOp_smul (A : E →L[ℂ] E) (ξ : ℝ) : expOp ((ξ : ℂ) • A) 1 = expOp A ξ := by
  rw [expOp, expOp, one_smul, smul_comm, Complex.coe_smul]

lemma hasDerivAt_expOp (A : E →L[ℂ] E) (ψ : E) (s : ℝ) :
    HasDerivAt (fun σ => expOp A σ ψ) (Complex.I • A (expOp A s ψ)) s := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • A) s
  have h2 := ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1
  simpa [expOp, Function.comp_def, ContinuousLinearMap.mul_apply] using h2

/-- The coefficients of `e^{iσA}`. -/
def cfE (σ : ℝ) (n : ℕ) : ℂ := ((n ! : ℂ))⁻¹ * ((σ : ℂ) * Complex.I) ^ n

lemma hasSum_expOp (A : E →L[ℂ] E) (ψ : E) (σ : ℝ) :
    HasSum (fun n => cfE σ n • (A ^ n) ψ) (expOp A σ ψ) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (σ • (Complex.I • A))).mapL
    (ContinuousLinearMap.apply ℂ E ψ)
  convert h using 1
  · funext n
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, cfE]
    rw [← Complex.coe_smul, smul_pow, smul_pow, smul_smul, ContinuousLinearMap.smul_apply, smul_smul,
      mul_pow]
  · rfl

lemma norm_cfE_le {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : ‖cfE σ n‖ ≤ (n ! : ℝ)⁻¹ := by
  rw [cfE, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hσ.1, Complex.norm_natCast]
  have : σ ^ n ≤ 1 := pow_le_one₀ hσ.1 hσ.2
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  calc (n ! : ℝ)⁻¹ * σ ^ n ≤ (n ! : ℝ)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

lemma norm_cfE_le_one {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : ‖cfE σ n‖ ≤ 1 := by
  refine (norm_cfE_le hσ n).trans ?_
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))

/-- The derivative of `cfE · n`. -/
def cfE' (σ : ℝ) (n : ℕ) : ℂ := ((n ! : ℂ))⁻¹ * (n * ((σ : ℂ) * Complex.I) ^ (n - 1) * Complex.I)

lemma hasDerivAt_cfE (σ : ℝ) (n : ℕ) : HasDerivAt (fun σ => cfE σ n) (cfE' σ n) σ := by
  have h1 : HasDerivAt (fun σ : ℝ => (σ : ℂ) * Complex.I) Complex.I σ := by
    simpa using (hasDerivAt_id (σ : ℂ)).comp_ofReal.mul_const Complex.I
  have h2 := (h1.pow n).const_mul ((n ! : ℂ))⁻¹
  simpa [cfE, cfE'] using h2

lemma norm_cfE'_le {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : ‖cfE' σ n‖ ≤ 1 := by
  rw [cfE', norm_mul, norm_inv, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hσ.1, Complex.norm_natCast,
    Complex.norm_natCast]
  have : σ ^ (n - 1) ≤ 1 := pow_le_one₀ hσ.1 hσ.2
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hn : (n : ℝ) ≤ n ! := by exact_mod_cast Nat.self_le_factorial n
  rw [inv_mul_le_one₀ hf]
  calc (n : ℝ) * σ ^ (n - 1) ≤ n * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact hn

lemma norm_pow_apply_le (A : E →L[ℂ] E) (ψ : E) (n : ℕ) : ‖(A ^ n) ψ‖ ≤ ‖A‖ ^ n * ‖ψ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, pow_succ', mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

lemma norm_invL_smul {L : ℝ} (hL : 0 < L) (v : E) : ‖((L : ℂ))⁻¹ • v‖ = L⁻¹ * ‖v‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]

/-- **Abstract Euler limit.** `U_0` is a unitary group with fixed space `S`, `W_L` are unitary
groups whose generators are `T + B_L` on `D(T)` (`T` the generator of `U_0`), and
`‖L B_L x - A x‖ ≤ (C/L)‖x‖`. Then `W_L(L) ψ → e^{iV} ψ` for `ψ ∈ S`, where `V = PAP`. -/
theorem tendsto_euler_abstract {U0 : ℝ → E →L[ℂ] E} (hU0 : UGroup U0)
    (hD : Dense {x : E | ∃ y, IsGen U0 x y}) {W : ℝ → ℝ → E →L[ℂ] E} (hW : ∀ L, UGroup (W L))
    {B : ℝ → E →L[ℂ] E} (hgen : ∀ L x y, IsGen U0 x y → IsGen (W L) x (y + B L x))
    {A : E →L[ℂ] E} {C : ℝ} (hB : ∀ L : ℝ, 0 < L → ∀ x, ‖(L : ℂ) • B L x - A x‖ ≤ C / L * ‖x‖)
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (hS : ∀ x, x ∈ S ↔ ∀ t, U0 t x = x)
    {V : E →L[ℂ] E} (hV : ∀ x, V x = S.starProjection (A (S.starProjection x)))
    {ψ : E} (hψ : ψ ∈ S) :
    Tendsto (fun L => W L L ψ) atTop (𝓝 (expOp V 1 ψ)) := by
  set P := S.starProjection with hPdef
  have hPP : ∀ x, P (P x) = P x := fun x =>
    (Submodule.starProjection_eq_self_iff).2 (S.starProjection_apply_mem x)
  set χ : ℝ → E := fun σ => expOp V σ ψ with hχdef
  -- `χ(σ) ∈ S`
  have hcomm : Commute P V := by
    ext x
    simp only [ContinuousLinearMap.mul_apply, hV, hPP]
  have hχS : ∀ σ, χ σ ∈ S := by
    intro σ
    have hc : Commute P (NormedSpace.exp (σ • (Complex.I • V))) :=
      ((hcomm.smul_right Complex.I).smul_right σ).exp_right
    rw [← Submodule.starProjection_eq_self_iff]
    show P (expOp V σ ψ) = expOp V σ ψ
    rw [expOp, ← ContinuousLinearMap.mul_apply, hc.eq, ContinuousLinearMap.mul_apply,
      (Submodule.starProjection_eq_self_iff).2 hψ]
  have hPχ : ∀ σ, P (χ σ) = χ σ := fun σ => (Submodule.starProjection_eq_self_iff).2 (hχS σ)
  -- `Q = (1 - P) A`
  set Q : E →L[ℂ] E := A - P ∘L A with hQdef
  have hQ : ∀ x, Q x = A x - P (A x) := fun x => rfl
  have hQS : ∀ x, Q x ∈ Sᗮ := fun x => by rw [hQ]; exact S.sub_starProjection_mem_orthogonal _
  have hVχ : ∀ σ, V (χ σ) = A (χ σ) - Q (χ σ) := by
    intro σ; rw [hV, hPχ, hQ]; abel
  have hχ0 : χ 0 = ψ := by simp [hχdef, expOp_zero]
  have hχd : ∀ σ, HasDerivAt χ (Complex.I • V (χ σ)) σ := fun σ => hasDerivAt_expOp V ψ σ
  have hχgen : ∀ σ, IsGen U0 (χ σ) 0 := fun σ => (isGen_zero_iff hU0 _).2 ((hS _).1 (hχS σ))
  -- series bounds
  have hser : ∀ σ, HasSum (fun n => cfE σ n • (V ^ n) ψ) (χ σ) := fun σ => hasSum_expOp V ψ σ
  set rχ : ℕ → ℝ := fun n => ‖ψ‖ * (‖V‖ ^ n / n !) with hrχ
  have hrχs : Summable rχ := (Real.summable_pow_div_factorial ‖V‖).mul_left _
  set Mχ := ∑' n, rχ n
  have hbχ : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ n, ‖cfE σ n • (V ^ n) ψ‖ ≤ rχ n := by
    intro σ hσ n
    rw [norm_smul, hrχ]
    have h1 := norm_cfE_le hσ n
    have h2 := norm_pow_apply_le V ψ n
    calc ‖cfE σ n‖ * ‖(V ^ n) ψ‖ ≤ (n ! : ℝ)⁻¹ * (‖V‖ ^ n * ‖ψ‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hχb : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖χ σ‖ ≤ Mχ := fun σ hσ =>
    by rw [← (hser σ).tsum_eq]; exact tsum_of_norm_bounded hrχs.hasSum (hbχ σ hσ)
  set r : ℕ → ℝ := fun n => ‖Q‖ * rχ n with hr
  have hrs : Summable r := hrχs.mul_left _
  have hbQ : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ n, ‖cfE σ n • Q ((V ^ n) ψ)‖ ≤ r n := by
    intro σ hσ n
    rw [← map_smul]
    exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbχ σ hσ n) (norm_nonneg _))
  have htail : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ,
      ‖Q (χ σ) - ∑ n ∈ Finset.range N, cfE σ n • Q ((V ^ n) ψ)‖ ≤ ∑' k, r (k + N) := by
    intro σ hσ N
    have hs : HasSum (fun n => cfE σ n • Q ((V ^ n) ψ)) (Q (χ σ)) := by
      have := (hser σ).mapL Q
      simpa only [map_smul] using this
    have e := hs.summable.sum_add_tsum_nat_add N
    rw [hs.tsum_eq] at e
    rw [← e, add_sub_cancel_left]
    exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hrs).hasSum
      (fun k => hbQ σ hσ (k + N))
  -- the bound on `B_L`
  have hBb : ∀ L : ℝ, 1 ≤ L → ∀ x, ‖B L x‖ ≤ L⁻¹ * ((‖A‖ + |C|) * ‖x‖) := by
    intro L hL x
    have hL0 : 0 < L := by linarith
    have h1 := hB L hL0 x
    have h2 : ‖(L : ℂ) • B L x‖ ≤ (‖A‖ + |C|) * ‖x‖ := by
      have h3 : ‖(L : ℂ) • B L x‖ ≤ ‖(L : ℂ) • B L x - A x‖ + ‖A x‖ := by
        have := norm_add_le ((L : ℂ) • B L x - A x) (A x)
        rwa [sub_add_cancel] at this
      have h4 : C / L * ‖x‖ ≤ |C| * ‖x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [div_le_iff₀ hL0]
        nlinarith [le_abs_self C, abs_nonneg C]
      have h5 := A.le_opNorm x
      nlinarith
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hL0.le] at h2
    rw [le_inv_mul_iff₀ hL0]
    exact h2
  -- the corrector
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sum_nat_add r)).2 (ε / 4) (by positivity)).exists
  set δ := ε / (4 * (N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hz : ∀ n : ℕ, -Q ((V ^ n) ψ) ∈ Sᗮ := fun n => Submodule.neg_mem _ (hQS _)
  choose x y hxy hnear using fun n => exists_isGen_near hU0 hD S hS (hz n) hδ0
  set c : ℝ → E := fun σ => ∑ n ∈ Finset.range N, cfE σ n • x n with hcdef
  set c' : ℝ → E := fun σ => ∑ n ∈ Finset.range N, cfE' σ n • x n with hc'def
  set yc : ℝ → E := fun σ => ∑ n ∈ Finset.range N, cfE σ n • y n with hycdef
  have hcd : ∀ σ, HasDerivAt c (c' σ) σ := by
    intro σ
    exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_cfE σ n).smul_const (x n)
  have hcgen : ∀ σ, IsGen U0 (c σ) (yc σ) := fun σ =>
    IsGen.sum _ fun n _ => (hxy n).smul (cfE σ n)
  set Cx := ∑ n ∈ Finset.range N, ‖x n‖
  have hcb : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖c σ‖ ≤ Cx := by
    intro σ hσ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cfE_le_one hσ n))
  have hc'b : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖c' σ‖ ≤ Cx := by
    intro σ hσ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cfE'_le hσ n))
  have hQy : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖Q (χ σ) + yc σ‖ ≤ ε / 2 := by
    intro σ hσ
    have e : Q (χ σ) + yc σ = (Q (χ σ) - ∑ n ∈ Finset.range N, cfE σ n • Q ((V ^ n) ψ)) +
        ∑ n ∈ Finset.range N, cfE σ n • (Q ((V ^ n) ψ) + y n) := by
      simp only [hycdef, smul_add, Finset.sum_add_distrib]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := htail σ hσ N
    have h1' : ∑' k, r (k + N) < ε / 4 := hN
    have h2 : ‖∑ n ∈ Finset.range N, cfE σ n • (Q ((V ^ n) ψ) + y n)‖ ≤ N * δ := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ n ∈ Finset.range N, ‖cfE σ n • (Q ((V ^ n) ψ) + y n)‖ ≤ δ := by
        intro n _
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_cfE_le_one hσ n)).trans ?_
        have := hnear n
        rw [show -Q ((V ^ n) ψ) - y n = -(Q ((V ^ n) ψ) + y n) by abel, norm_neg] at this
        exact this.le
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have h3 : (N : ℝ) * δ ≤ ε / 4 := by
      rw [hδ, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set K := |C| * Mχ + (‖A‖ + |C|) * Cx + Cx
  have hK : 0 ≤ K := by
    have : 0 ≤ Mχ := le_trans (norm_nonneg _) (hχb 0 ⟨le_rfl, zero_le_one⟩)
    have : 0 ≤ Cx := Finset.sum_nonneg fun n _ => norm_nonneg _
    positivity
  refine ⟨max 1 (4 * (K + 2 * Cx) / ε + 1), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have hLK : 4 * (K + 2 * Cx) / ε < L := by linarith [le_max_right 1 (4 * (K + 2 * Cx) / ε + 1)]
  -- the corrected path
  set χt : ℝ → E := fun σ => χ σ + ((L : ℂ))⁻¹ • c σ with hχt
  set κ : ℝ → E := fun σ => B L (χ σ) + ((L : ℂ))⁻¹ • (yc σ + B L (c σ)) with hκ
  have hgt : ∀ σ, IsGen (W L) (χt σ) (κ σ) := by
    intro σ
    have h1 := hgen L _ _ (hχgen σ)
    rw [zero_add] at h1
    exact h1.add ((hgen L _ _ (hcgen σ)).smul _)
  have hdt : ∀ σ, HasDerivAt χt (Complex.I • V (χ σ) + ((L : ℂ))⁻¹ • c' σ) σ := fun σ =>
    (hχd σ).add ((hcd σ).const_smul _)
  have hLI : ((L : ℂ) * Complex.I) * ((L : ℂ))⁻¹ = Complex.I := by
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    field_simp
  have hdef : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ‖(Complex.I • V (χ σ) + ((L : ℂ))⁻¹ • c' σ) - ((L : ℂ) * Complex.I) • κ σ‖ ≤
        ε / 2 + K / L := by
    intro σ hσ
    have e : (Complex.I • V (χ σ) + ((L : ℂ))⁻¹ • c' σ) - ((L : ℂ) * Complex.I) • κ σ =
        Complex.I • (A (χ σ) - (L : ℂ) • B L (χ σ)) - Complex.I • (Q (χ σ) + yc σ) -
          Complex.I • B L (c σ) + ((L : ℂ))⁻¹ • c' σ := by
      rw [hκ]
      simp only []
      rw [smul_add, smul_smul, hLI, hVχ]
      module
    rw [e]
    have hI : ∀ v : E, ‖Complex.I • v‖ = ‖v‖ := fun v => by rw [norm_smul, Complex.norm_I, one_mul]
    have b1 : ‖A (χ σ) - (L : ℂ) • B L (χ σ)‖ ≤ |C| / L * Mχ := by
      rw [norm_sub_rev]
      refine (hB L hL0 _).trans ?_
      have : C / L ≤ |C| / L := div_le_div_of_nonneg_right (le_abs_self C) hL0.le
      exact mul_le_mul this (hχb σ hσ) (norm_nonneg _) (by positivity)
    have b2 := hQy σ hσ
    have b3 : ‖B L (c σ)‖ ≤ L⁻¹ * ((‖A‖ + |C|) * Cx) :=
      (hBb L hL1 _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcb σ hσ) (by positivity)) (by positivity))
    have b4 : ‖((L : ℂ))⁻¹ • c' σ‖ ≤ L⁻¹ * Cx := by
      rw [norm_invL_smul hL0]; exact mul_le_mul_of_nonneg_left (hc'b σ hσ) (by positivity)
    have tri : ‖Complex.I • (A (χ σ) - (L : ℂ) • B L (χ σ)) - Complex.I • (Q (χ σ) + yc σ) -
          Complex.I • B L (c σ) + ((L : ℂ))⁻¹ • c' σ‖ ≤
        ‖A (χ σ) - (L : ℂ) • B L (χ σ)‖ + ‖Q (χ σ) + yc σ‖ + ‖B L (c σ)‖ +
          ‖((L : ℂ))⁻¹ • c' σ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hI _).le)
      refine (norm_sub_le _ _).trans (add_le_add (hI _).le (hI _).le)
    refine tri.trans ?_
    have hKL : K / L = |C| / L * Mχ + L⁻¹ * ((‖A‖ + |C|) * Cx) + L⁻¹ * Cx := by
      simp only [K]; field_simp
    rw [hKL]
    linarith
  have key := norm_ugroup_sub_le (hW L) L hdt hgt hdef
  -- conclusion
  have hinv : W L L (W L (-L) (χ 1)) = χ 1 := by
    have := ugroup_neg_apply (hW L) (-L) (χ 1)
    rwa [neg_neg] at this
  rw [dist_eq_norm]
  have e : W L L ψ - χ 1 = W L L (-(W L (-L) (χt 1) - χt 0) - ((L : ℂ))⁻¹ • c 0 +
      ((L : ℂ))⁻¹ • W L (-L) (c 1)) := by
    conv_lhs => rw [← hinv]
    rw [← map_sub]
    congr 1
    simp only [hχt, map_add, map_smul, hχ0]
    abel
  rw [e, ugroup_norm (hW L)]
  have hc0 := hcb 0 ⟨le_rfl, zero_le_one⟩
  have hc1 := hcb 1 ⟨zero_le_one, le_rfl⟩
  calc ‖-(W L (-L) (χt 1) - χt 0) - ((L : ℂ))⁻¹ • c 0 + ((L : ℂ))⁻¹ • W L (-L) (c 1)‖
      ≤ ‖W L (-L) (χt 1) - χt 0‖ + L⁻¹ * ‖c 0‖ + L⁻¹ * ‖c 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sub_le _ _).trans (add_le_add (norm_neg _).le ?_)
          rw [norm_invL_smul hL0]
        · rw [norm_invL_smul hL0, ugroup_norm (hW L)]
    _ ≤ ε / 2 + K / L + L⁻¹ * Cx + L⁻¹ * Cx := by
        gcongr
    _ = ε / 2 + (K + 2 * Cx) / L := by field_simp; ring
    _ < ε := by
        have : (K + 2 * Cx) / L < ε / 4 := by
          rw [div_lt_iff₀ hL0]
          rw [div_lt_iff₀ hε] at hLK
          nlinarith
        linarith

end Abstract

section Chain

variable {d : ℕ} [NeZero d] (η : Bond d)

/-- **lem:euler (Euler limit)**: for `ψ ∈ Ran P` and `ξ ∈ ℝ`,
`e^{iLK(ξ/L)} ψ → e^{iξV_E} ψ` as `L → ∞`. Here `e^{itK(k)} = U_t(k)` is the fibre dynamics
(`Kfib`), `P` the projection onto `ker K(0)` (`PE`, `kerK0`) and `V_E = PK'P` (`VE`). -/
theorem euler_limit (ξ : ℝ) {ψ : Kf d} (hψ : ψ ∈ kerK0 η) :
    Tendsto (fun L : ℝ => η.Uf L (ξ / L) ψ) atTop (𝓝 (expOp (VE η) ξ ψ)) := by
  have hB : ∀ L : ℝ, 0 < L → ∀ x, ‖(L : ℂ) • Bk η (ξ / L) x - ((ξ : ℂ) • Kd η) x‖ ≤
      12 * η.M * ξ ^ 2 / L * ‖x‖ := by
    intro L hL x
    have h := norm_Bk_sub_le η (ξ / L) x
    have e : (L : ℂ) • Bk η (ξ / L) x - ((ξ : ℂ) • Kd η) x =
        (L : ℂ) • (Bk η (ξ / L) x - ((ξ / L : ℝ) : ℂ) • Kd η x) := by
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      rw [ContinuousLinearMap.smul_apply, smul_sub, smul_smul]
      congr 2
      push_cast
      field_simp
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
    calc L * ‖Bk η (ξ / L) x - ((ξ / L : ℝ) : ℂ) • Kd η x‖
        ≤ L * (12 * η.M * (ξ / L) ^ 2 * ‖x‖) := mul_le_mul_of_nonneg_left h hL.le
      _ = 12 * η.M * ξ ^ 2 / L * ‖x‖ := by field_simp
  have h := tendsto_euler_abstract (η.uGroup_Uf 0) (dense_dom_Uf η 0)
    (W := fun L t => η.Uf t (ξ / L)) (fun L => η.uGroup_Uf (ξ / L)) (B := fun L => Bk η (ξ / L))
    (fun L x y hxy => (isGen_fib_iff η (ξ / L) x y).1 hxy) (A := (ξ : ℂ) • Kd η) hB
    (kerK0 η) (fun x => Iff.rfl) (V := (ξ : ℂ) • VE η) (fun x => by
      simp only [ContinuousLinearMap.smul_apply, VE, PE, ContinuousLinearMap.comp_apply, map_smul])
    hψ
  rwa [expOp_smul] at h

end Chain

end Kpz.Singlet
