import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Contraction semigroups give positive definite functions (lem:noise-pd).

Let `S(t)`, `t ≥ 0`, be a semigroup of contractions on a complex Hilbert space. For times
`a ≤ b` put `K(a, b)(x, y) = ⟨x, S(b - a) y⟩`, and extend `K` to `a > b` so that it is Hermitian.
Then `Σ_{i,j} K(τ_i, τ_j)(h_i, h_j) ≥ 0` for all finite families of times `τ_i` and vectors `h_i`
(`semQ_nonneg`). Consequently `t ↦ ⟨e, S(t) e⟩` for `t ≥ 0`, extended by
`t ↦ conj ⟨e, S(-t) e⟩` for `t < 0`, is positive definite (`posDef_semigroup`).

The manuscript obtains positive definiteness by averaging Gram matrices over the noise paths
(proof of lem:noise-pd). The proof here uses only the semigroup law and the contraction property: remove
the earliest time `τ₀`; if `τ₁` is the next one and `A = S(τ₁ - τ₀)`, the terms involving `h₀`
are those of the family with `h₁` replaced by `h₁ + A* h₀`, up to `‖h₀‖² - ‖A* h₀‖² ≥ 0`. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_self_ofReal_sq (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- The Hermitian kernel `K(a, b)(x, y)` of a semigroup. -/
def semKer (S : ℝ → E →L[ℂ] E) (a b : ℝ) (x y : E) : ℂ :=
  if a ≤ b then ⟪x, S (b - a) y⟫_ℂ else conj ⟪y, S (a - b) x⟫_ℂ

/-- The quadratic form `Σ_{i,j ∈ s} K(τ_i, τ_j)(h_i, h_j)`. -/
def semQ (S : ℝ → E →L[ℂ] E) {ι : Type*} (s : Finset ι) (τ : ι → ℝ) (h : ι → E) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, semKer S (τ i) (τ j) (h i) (h j)

variable (S : ℝ → E →L[ℂ] E)

theorem semKer_self (hS0 : S 0 = 1) (a : ℝ) (x y : E) : semKer S a a x y = ⟪x, y⟫_ℂ := by
  unfold semKer
  rw [ite_eq_left le_rfl, sub_self, hS0, one_apply_eq_self]

theorem semKer_conj (hS0 : S 0 = 1) (a b : ℝ) (x y : E) :
    semKer S b a y x = conj (semKer S a b x y) := by
  rcases lt_trichotomy a b with h | rfl | h
  · unfold semKer
    rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]
  · rw [semKer_self S hS0, semKer_self S hS0, inner_conj_symm]
  · unfold semKer
    rw [ite_eq_left h.le, ite_eq_right (not_le.2 h), Complex.conj_conj]

theorem semKer_add_left (a b : ℝ) (x x' y : E) :
    semKer S a b (x + x') y = semKer S a b x y + semKer S a b x' y := by
  unfold semKer
  split_ifs
  · rw [inner_add_left]
  · rw [map_add, inner_add_right, map_add]

theorem semKer_add_right (a b : ℝ) (x y y' : E) :
    semKer S a b x (y + y') = semKer S a b x y + semKer S a b x y' := by
  unfold semKer
  split_ifs
  · rw [map_add, inner_add_right]
  · rw [inner_add_left, map_add]

theorem semKer_zero_left (a b : ℝ) (y : E) : semKer S a b 0 y = 0 := by
  unfold semKer
  split_ifs <;> simp

theorem semKer_zero_right (a b : ℝ) (x : E) : semKer S a b x 0 = 0 := by
  unfold semKer
  split_ifs <;> simp

variable [CompleteSpace E]

/-- For `a ≤ c ≤ b`, `K(a, b)(x, y) = K(c, b)(S(c - a)* x, y)`. -/
theorem semKer_factor (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t) {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (x y : E) :
    semKer S a b x y = semKer S c b (ContinuousLinearMap.adjoint (S (c - a)) x) y := by
  unfold semKer
  rw [ite_eq_left (hac.trans hcb), ite_eq_left hcb, ContinuousLinearMap.adjoint_inner_left,
    show b - a = (c - a) + (b - c) by ring, hadd _ _ (by linarith) (by linarith)]
  rfl

omit [CompleteSpace E] in
/-- The expansion of the form after adding a vector at one index. -/
theorem semQ_add_single {ι : Type*} [DecidableEq ι] (hS0 : S 0 = 1) (s : Finset ι) (τ : ι → ℝ)
    (h : ι → E) {i₁ : ι} (hi₁ : i₁ ∈ s) (x : E) :
    semQ S s τ (h + Pi.single i₁ x) = semQ S s τ h + ∑ j ∈ s, semKer S (τ i₁) (τ j) x (h j)
      + ∑ i ∈ s, semKer S (τ i) (τ i₁) (h i) x + ⟪x, x⟫_ℂ := by
  have hg : ∀ i ∈ s, ∀ (f : E → ℂ), f 0 = 0 →
      ∑ j ∈ s, f ((Pi.single i₁ x : ι → E) j) = f x := by
    intro i _ f hf
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hj
      simp [hj, hf]
    · intro h; exact absurd hi₁ h
  unfold semQ
  simp only [Pi.add_apply, semKer_add_left, semKer_add_right, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ s, ∑ j ∈ s, semKer S (τ i) (τ j) (h i) ((Pi.single i₁ x : ι → E) j)
      = ∑ i ∈ s, semKer S (τ i) (τ i₁) (h i) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hj
      simp [hj, semKer_zero_right]
    · intro h; exact absurd hi₁ h
  have e2 : ∑ i ∈ s, ∑ j ∈ s, semKer S (τ i) (τ j) ((Pi.single i₁ x : ι → E) i) (h j)
      = ∑ j ∈ s, semKer S (τ i₁) (τ j) x (h j) := by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i _ hi
      simp [hi, semKer_zero_left]
    · intro h; exact absurd hi₁ h
  have e3 : ∑ i ∈ s, ∑ j ∈ s, semKer S (τ i) (τ j) ((Pi.single i₁ x : ι → E) i)
      ((Pi.single i₁ x : ι → E) j) = ⟪x, x⟫_ℂ := by
    rw [Finset.sum_eq_single i₁, Finset.sum_eq_single i₁]
    · simp [semKer_self S hS0]
    · intro j _ hj
      simp [hj, semKer_zero_right]
    · intro h; exact absurd hi₁ h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi, semKer_zero_left]
    · intro h; exact absurd hi₁ h
  rw [e1, e2, e3]
  ring

/-- **Contraction semigroups give positive semidefinite kernels.** -/
theorem semQ_nonneg (hS0 : S 0 = 1) (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hc : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1) {ι : Type*} [DecidableEq ι] (τ : ι → ℝ) (s : Finset ι)
    (h : ι → E) : 0 ≤ (semQ S s τ h).re ∧ (semQ S s τ h).im = 0 := by
  induction s using Finset.strongInduction generalizing h with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [semQ]
  obtain ⟨i₀, hi₀, hmin₀⟩ := Finset.exists_min_image s τ hne
  set s' := s.erase i₀ with hs'
  have hsub : s' ⊂ s := Finset.erase_ssubset hi₀
  -- split off the index `i₀`
  have hsplit : semQ S s τ h = ⟪h i₀, h i₀⟫_ℂ + ∑ j ∈ s', semKer S (τ i₀) (τ j) (h i₀) (h j)
      + ∑ i ∈ s', semKer S (τ i) (τ i₀) (h i) (h i₀) + semQ S s' τ h := by
    unfold semQ
    rw [← Finset.add_sum_erase s _ hi₀, ← Finset.add_sum_erase s _ hi₀, semKer_self S hS0]
    have : ∀ i ∈ s', ∑ j ∈ s, semKer S (τ i) (τ j) (h i) (h j)
        = semKer S (τ i) (τ i₀) (h i) (h i₀) + ∑ j ∈ s', semKer S (τ i) (τ j) (h i) (h j) :=
      fun i _ => (Finset.add_sum_erase s _ hi₀).symm
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    ring
  rcases s'.eq_empty_or_nonempty with hemp | hne'
  · rw [hsplit, hemp]
    simp only [Finset.sum_empty, add_zero, semQ]
    rw [inner_self_ofReal_sq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  obtain ⟨i₁, hi₁, hmin₁⟩ := Finset.exists_min_image s' τ hne'
  have h01 : τ i₀ ≤ τ i₁ := hmin₀ i₁ (Finset.mem_of_mem_erase hi₁)
  set A : E →L[ℂ] E := S (τ i₁ - τ i₀) with hA
  set x : E := ContinuousLinearMap.adjoint A (h i₀) with hx
  have hrow : ∀ j ∈ s', semKer S (τ i₀) (τ j) (h i₀) (h j) = semKer S (τ i₁) (τ j) x (h j) :=
    fun j hj => semKer_factor S hadd h01 (hmin₁ j hj) _ _
  have hcol : ∀ i ∈ s', semKer S (τ i) (τ i₀) (h i) (h i₀) = semKer S (τ i) (τ i₁) (h i) x := by
    intro i hi
    rw [semKer_conj S hS0 (τ i₀) (τ i), hrow i hi, ← semKer_conj S hS0]
  have key : semQ S s τ h = semQ S s' τ (h + Pi.single i₁ x)
      + (((‖h i₀‖ ^ 2 - ‖x‖ ^ 2 : ℝ)) : ℂ) := by
    rw [hsplit, semQ_add_single S hS0 s' τ h hi₁ x, Finset.sum_congr rfl hrow,
      Finset.sum_congr rfl hcol, inner_self_ofReal_sq, inner_self_ofReal_sq]
    push_cast
    ring
  have hxle : ‖x‖ ≤ ‖h i₀‖ := by
    calc ‖x‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖h i₀‖ := (ContinuousLinearMap.adjoint A).le_opNorm _
      _ = ‖A‖ * ‖h i₀‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖h i₀‖ := by
        gcongr
        exact hc _ (by linarith)
      _ = ‖h i₀‖ := one_mul _
  obtain ⟨ih1, ih2⟩ := ih s' hsub (h + Pi.single i₁ x)
  rw [key, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, ih2, add_zero]
  refine ⟨add_nonneg ih1 ?_, rfl⟩
  have : ‖x‖ ^ 2 ≤ ‖h i₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxle 2
  linarith

/-- **Contraction semigroups give positive definite functions.** For `e : E`, the function
`φ(t) = ⟨e, S(t) e⟩` (`t ≥ 0`), `φ(t) = conj ⟨e, S(-t) e⟩` (`t < 0`) satisfies: for all
`z_i ∈ ℂ` and `t_i ∈ ℝ`, `Σ_{i,j} z_i z̄_j φ(t_i - t_j)` is real and nonnegative. -/
theorem posDef_semigroup (hS0 : S 0 = 1) (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hc : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1) (e : E) (m : ℕ) (z : Fin m → ℂ) (t : Fin m → ℝ) :
    let φ : ℝ → ℂ := fun u => if 0 ≤ u then ⟪e, S u e⟫_ℂ else conj ⟪e, S (-u) e⟫_ℂ
    0 ≤ (∑ i, ∑ j, z i * star (z j) * φ (t i - t j)).re ∧
      (∑ i, ∑ j, z i * star (z j) * φ (t i - t j)).im = 0 := by
  intro φ
  have h := semQ_nonneg S hS0 hadd hc t Finset.univ (fun i => z i • e)
  have e1 : semQ S Finset.univ t (fun i => z i • e)
      = ∑ i, ∑ j, z i * star (z j) * φ (t i - t j) := by
    unfold semQ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold semKer
    simp only [φ]
    by_cases hji : t j ≤ t i
    · rw [ite_eq_left hji, ite_eq_left (by linarith), inner_smul_left, map_smul, inner_smul_right,
        Complex.star_def]
      ring
    · rw [ite_eq_right hji, ite_eq_right (by linarith), neg_sub, map_smul, inner_smul_left, inner_smul_right,
        map_mul, map_mul, Complex.conj_conj, Complex.star_def]
      ring
  rw [← e1]
  exact h

end Kpz.Noise
