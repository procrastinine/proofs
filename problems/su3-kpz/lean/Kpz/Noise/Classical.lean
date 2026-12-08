import Kpz.Noise.Class
import Kpz.Noise.Tensor
import Kpz.Noise.Charge
import Kpz.Noise.Semigroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Lie.Basic

/-! Diagonal derivative forces a random walk (thm:classical): proof of
`Kpz.Noise.ClassicalWalk`.

The proof differs from the one in the manuscript in three places; the steps are:

* *Infinitesimal covariance.* Covariance under `SU(d)` gives covariance under `U(d)` (a unitary is
  a scalar times a special unitary), and differentiating along the one-parameter unitary groups
  `1 + (cos θ - 1) P + sin θ A` gives `𝓛 ⁅Q_g, X⁆ = ⁅Q_g, 𝓛 X⁆` for the total charge `Q_g` of
  every one-site matrix `g` (`Kpz.Noise.LieCov`).
* *Single-site form.* The one-site identity `Σ_{a,b} [E_ab, [E_ba, q]] = 2d q` for traceless `q`
  is transported by the infinitesimal covariance to `Z = 𝓛 q_{x₀}`:
  `Σ_{a,b} ⁅Q_{E_ab}, ⁅Q_{E_ba}, Z⁆⁆ = 2d Z`. When `Z` is diagonal, the diagonal entries of this
  identity give, for the diagonal `z` of `Z`, the equation
  `d z(w) = Σ_x Σ_c (z(w) - z(w with colour c at x))` (`Kpz.Noise.casimir_identity`). The operators
  `z ↦ Σ_c (z(w) - z(w with colour c at x))` are commuting, self-adjoint and satisfy `P_x² = d P_x`;
  the equation forces `P_x P_y z = 0` for `x ≠ y`, so `z` is a sum of one-site functions
  (`Kpz.Noise.single_site_form`). This replaces the exact-support decomposition of the
  manuscript.
* *Rates.* The one-site functions are matched with `q` site by site, and the commutator relations
  propagate the result from `q` to every traceless one-site matrix
  (`Kpz.Noise.exists_rates`); this replaces Schur's lemma. Translation invariance makes the rates
  independent of the site, `𝓛 Q = 0` gives `Σ_y c_y = 0`, and positivity of `e^{t𝓛}` gives
  `c_y ≥ 0` for `y ≠ 0` from the one-sided derivative at `t = 0` of a nonnegative diagonal
  matrix element.
* *Random walk.* The span of the `q_{x₀+x}` is invariant, and the correlation `c_t(x)` is the
  kernel `exp(t C) δ_0` of the generator `C f(x) = Σ_y c_y f(x - y)` on `ℤ_L`
  (`Kpz.Noise.walkKernel`), which is nonnegative and sums to one. A Hamiltonian generator has
  vanishing diagonal matrix elements in a product eigenbasis of `q`, which forces
  `[H, q_x] = 0`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
open Fin.NatCast

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### One-site operators -/

theorem siteOp_mul_siteOp_same (x : Fin L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x A * siteOp x B : Op d L) = siteOp x (A * B) := by
  ext w w'
  rw [siteOp_mul_apply, siteOp_apply]
  by_cases h : w' = Function.update w x (w' x)
  · rw [ite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [siteOp_apply, Function.update_idem, Function.update_self, ← h, ite_eq_left rfl]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [siteOp_apply, Function.update_idem, ite_eq_right h, mul_zero]

theorem siteOp_mul_siteOp_apply_of_ne {x y : Fin L} (hxy : x ≠ y) (A B : Matrix (Fin d) (Fin d) ℂ)
    (w w' : Config d L) :
    (siteOp x A * siteOp y B : Op d L) w w' =
      if ∀ z, z ≠ x → z ≠ y → w z = w' z then A (w x) (w' x) * B (w y) (w' y) else 0 := by
  rw [siteOp_mul_apply, Finset.sum_eq_single (w' x)]
  · rw [siteOp_apply, Function.update_of_ne hxy.symm]
    by_cases h : ∀ z, z ≠ x → z ≠ y → w z = w' z
    · rw [ite_eq_left h, ite_eq_left]
      funext z
      by_cases hzy : z = y
      · rw [hzy, Function.update_self]
      · rw [Function.update_of_ne hzy]
        by_cases hzx : z = x
        · rw [hzx, Function.update_self]
        · rw [Function.update_of_ne hzx, h z hzx hzy]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      intro h'
      apply h
      intro z hzx hzy
      rw [h', Function.update_of_ne hzy, Function.update_of_ne hzx]
  · intro a _ ha
    rw [siteOp_apply, ite_eq_right, mul_zero]
    intro h'
    apply ha
    have := congrFun h' x
    rw [Function.update_of_ne hxy, Function.update_self] at this
    exact this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem siteOp_mul_siteOp_comm {x y : Fin L} (hxy : x ≠ y) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x A * siteOp y B : Op d L) = siteOp y B * siteOp x A := by
  ext w w'
  rw [siteOp_mul_siteOp_apply_of_ne hxy, siteOp_mul_siteOp_apply_of_ne hxy.symm, mul_comm]
  exact if_congr ⟨fun h z hy hx => h z hx hy, fun h z hx hy => h z hy hx⟩ rfl rfl

theorem siteOp_sub (x : Fin L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x (A - B) : Op d L) = siteOp x A - siteOp x B := by
  rw [sub_eq_add_neg, siteOp_add, sub_eq_add_neg, ← neg_one_smul ℂ B, siteOp_smul, neg_one_smul]

theorem siteOp_zero (x : Fin L) : (siteOp x (0 : Matrix (Fin d) (Fin d) ℂ) : Op d L) = 0 := by
  have := siteOp_smul (L := L) x 0 (0 : Matrix (Fin d) (Fin d) ℂ)
  rwa [zero_smul, zero_smul] at this

theorem siteOp_sum {ι : Type*} (x : Fin L) (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    (siteOp x (∑ i ∈ s, f i) : Op d L) = ∑ i ∈ s, siteOp x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [siteOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, siteOp_add, ih]

theorem siteOp_lie (x : Fin L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    ⁅(siteOp x A : Op d L), siteOp x B⁆ = siteOp x ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, siteOp_sub, siteOp_mul_siteOp_same, siteOp_mul_siteOp_same]

theorem charge_lie_siteOp (A B : Matrix (Fin d) (Fin d) ℂ) (y : Fin L) :
    ⁅(charge L A : Op d L), siteOp y B⁆ = siteOp y ⁅A, B⁆ := by
  unfold charge
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single y, ← Ring.lie_def, siteOp_lie]
  · intro x _ hx
    rw [siteOp_mul_siteOp_comm hx, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem charge_sub (A B : Matrix (Fin d) (Fin d) ℂ) :
    (charge L (A - B) : Op d L) = charge L A - charge L B := by
  unfold charge
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => siteOp_sub x A B

/-! ### Matrix units -/

theorem unit_mul_unit (p q r s : Fin d) :
    unit p q * unit r s = if q = r then unit p s else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single q]
    · simp only [unit_apply]
      split_ifs <;> simp_all
    · intro c _ hc
      simp [unit_apply, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [unit_apply]
    split_ifs with h1 h2 <;> simp_all

theorem unit_conjTranspose (p q : Fin d) : (unit p q)ᴴ = unit q p := by
  ext a b
  simp only [conjTranspose_apply, unit_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem diagonal_eq_sum_unit (v : Fin d → ℂ) : diagonal v = ∑ a, v a • unit a a := by
  ext i j
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [Matrix.smul_apply, unit_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨rfl, -⟩
      exact hb rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h rfl

theorem matrix_eq_sum_unit (g : Matrix (Fin d) (Fin d) ℂ) : g = ∑ a, ∑ b, g a b • unit a b := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i, Matrix.sum_apply, Finset.sum_eq_single j]
  · simp [unit_apply]
  · intro b _ hb
    simp [unit_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [unit_apply, Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unit_mul_diagonal (a b : Fin d) (v : Fin d → ℂ) :
    unit a b * diagonal v = v b • unit a b := by
  ext i j
  rw [mul_diagonal, Matrix.smul_apply, unit_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.2]; ring
  · simp

theorem diagonal_mul_unit (a b : Fin d) (v : Fin d → ℂ) :
    diagonal v * unit a b = v a • unit a b := by
  ext i j
  rw [diagonal_mul, Matrix.smul_apply, unit_apply, smul_eq_mul]
  split_ifs with h
  · rw [h.1]
  · simp

theorem lie_unit_diagonal (a b : Fin d) (v : Fin d → ℂ) :
    ⁅unit a b, diagonal v⁆ = (v b - v a) • unit a b := by
  rw [Ring.lie_def, unit_mul_diagonal, diagonal_mul_unit, sub_smul]

theorem lie_unit_unit (a b : Fin d) : ⁅unit b a, unit a b⁆ = unit b b - unit a a := by
  simp [Ring.lie_def, unit_mul_unit]

/-! ### From the group to the Lie algebra -/

theorem diagAct_eq_conjU (U : Matrix (Fin d) (Fin d) ℂ) (X : Op d L) :
    diagAct U X = conjU U X := by
  unfold diagAct conjU
  rw [← tensorPow_conjTranspose]
  rfl

theorem tensorPow_smul (c : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPow (c • U) : Op d L) = c ^ L • tensorPow U := by
  ext w w'
  rw [tensorPow_apply, Matrix.smul_apply, tensorPow_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem conjU_smul_left {c : ℂ} (hc : c * star c = 1) (U : Matrix (Fin d) (Fin d) ℂ)
    (X : Op d L) : conjU (c • U) X = conjU U X := by
  unfold conjU
  rw [conjTranspose_smul, tensorPow_smul, tensorPow_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← mul_pow, hc, one_pow, one_smul]

/-- Covariance under `SU(d)` gives covariance under every unitary `U`: `U` is a phase times an
element of `SU(d)`, and the phase drops out of the conjugation. -/
theorem covariant_unitary (hd : 0 < d) (𝓛 : Op d L →ₗ[ℂ] Op d L)
    (hcov : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ X : Op d L,
      𝓛 (diagAct U X) = diagAct U (𝓛 X))
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) (X : Op d L) :
    𝓛 (conjU U X) = conjU U (𝓛 X) := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq U.det hd
  have hdet : star U.det * U.det = 1 := by
    have := congrArg det hU
    rwa [det_mul, det_conjTranspose, det_one] at this
  have hnorm : ‖μ‖ = 1 := by
    have h1 : ‖U.det‖ ^ 2 = 1 := by
      have h2 := Complex.conj_mul' U.det
      rw [show conj U.det = star U.det from rfl, hdet] at h2
      exact_mod_cast h2.symm
    rw [← hμ, norm_pow, ← pow_mul] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 h1
  have hμμ : μ * star μ = 1 := by
    rw [show star μ = conj μ from rfl, Complex.mul_conj', hnorm]
    simp
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hV : μ⁻¹ • U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · rw [star_smul, Matrix.star_eq_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, hU,
        smul_smul, star_inv₀, ← mul_inv, mul_comm, hμμ, inv_one, one_smul]
    · rw [det_smul, Fintype.card_fin, ← hμ, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hμ0)]
  have hUV : U = μ • (μ⁻¹ • U) := by rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have h := hcov _ hV X
  rw [diagAct_eq_conjU, diagAct_eq_conjU] at h
  rw [hUV, conjU_smul_left hμμ, conjU_smul_left hμμ, h]

/-- Entrywise derivative of a product of matrix-valued functions. -/
theorem hasDerivAt_mul_apply {n : Type*} [Fintype n] {M N : ℝ → Matrix n n ℂ}
    {M' N' : Matrix n n ℂ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t)
    (hN : ∀ i j, HasDerivAt (fun s => N s i j) (N' i j) t) (i k : n) :
    HasDerivAt (fun s => (M s * N s) i k) ((M' * N t + M t * N') i k) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hM i j).mul (hN j k)

theorem hasDerivAt_conjTranspose_apply {n : Type*} {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ}
    {t : ℝ} (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (i j : n) :
    HasDerivAt (fun s => (M s)ᴴ i j) (M'ᴴ i j) t := by
  simp only [conjTranspose_apply]
  exact (hM j i).star

/-- A linear map of the operators is a linear combination of the matrix entries. -/
theorem linear_apply_eq_sum (𝓛 : Op d L →ₗ[ℂ] Op d L) (Y : Op d L) (w w' : Config d L) :
    𝓛 Y w w' = ∑ v, ∑ v', Y v v' * 𝓛 (single v v' (1 : ℂ)) w w' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [show single v v' (Y v v') = Y v v' • single v v' (1 : ℂ) by
    rw [smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

theorem hasDerivAt_linear_apply (𝓛 : Op d L →ₗ[ℂ] Op d L) {Y : ℝ → Op d L} {Y' : Op d L} {t : ℝ}
    (hY : ∀ v v', HasDerivAt (fun s => Y s v v') (Y' v v') t) (w w' : Config d L) :
    HasDerivAt (fun s => 𝓛 (Y s) w w') (𝓛 Y' w w') t := by
  rw [show (fun s => 𝓛 (Y s) w w') = fun s => ∑ v, ∑ v', Y s v v' * 𝓛 (single v v' (1 : ℂ)) w w'
    from funext fun s => linear_apply_eq_sum 𝓛 (Y s) w w', linear_apply_eq_sum 𝓛 Y' w w']
  exact HasDerivAt.fun_sum fun v _ => HasDerivAt.fun_sum fun v' _ => (hY v v').mul_const _

theorem prod_one_apply_erase (j : Fin L) (w v : Config d L) :
    ∏ k ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℂ) (w k) (v k) =
      if v = Function.update w j (v j) then 1 else 0 := by
  by_cases h : v = Function.update w j (v j)
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun k hk => ?_
    rw [Matrix.one_apply, ite_eq_left]
    rw [h, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rw [ite_eq_right h]
    have : ∃ k, k ≠ j ∧ w k ≠ v k := by
      by_contra hk
      push Not at hk
      apply h
      funext k
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
      · rw [Function.update_of_ne hkj, hk k hkj]
    obtain ⟨k, hkj, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ _⟩)
      (by rw [Matrix.one_apply, ite_eq_right hk])

theorem neg_charge (A : Matrix (Fin d) (Fin d) ℂ) : (charge L (-A) : Op d L) = -charge L A := by
  rw [← neg_one_smul ℂ A, charge_smul, neg_one_smul]

/-- **Infinitesimal covariance.** If `𝓛` is covariant under a differentiable family of one-site
matrices `R θ` with `R 0 = 1` and `R'(0) = A`, where `A* = -A`, then `𝓛` commutes with the
commutator with the total charge of `A`. -/
theorem lie_of_family (𝓛 : Op d L →ₗ[ℂ] Op d L) (R : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hR0 : R 0 = 1) (A : Matrix (Fin d) (Fin d) ℂ) (hA : Aᴴ = -A)
    (hder : ∀ a b, HasDerivAt (fun θ => R θ a b) (A a b) 0)
    (hcov : ∀ θ (X : Op d L), 𝓛 (diagAct (R θ) X) = diagAct (R θ) (𝓛 X)) (X : Op d L) :
    𝓛 ⁅charge L A, X⁆ = ⁅charge L A, 𝓛 X⁆ := by
  set T : ℝ → Op d L := fun θ => Matrix.of fun w v : Config d L => ∏ j, R θ (w j) (v j) with hT
  have hT0 : T 0 = 1 := by
    simp only [hT, hR0]
    exact tensorPow_one
  have hTd : ∀ w v, HasDerivAt (fun θ => T θ w v) (charge L A w v) 0 := by
    intro w v
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := 0)
      (f := fun j θ => R θ (w j) (v j)) (fun j _ => hder (w j) (v j))
    refine (show HasDerivAt (fun θ => T θ w v) _ 0 from h).congr_deriv ?_
    unfold charge
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR0, prod_one_apply_erase, siteOp_apply, smul_eq_mul]
    split_ifs <;> simp
  have key : ∀ (Y : Op d L) w w',
      HasDerivAt (fun θ => diagAct (R θ) Y w w') (⁅charge L A, Y⁆ w w') 0 := by
    intro Y w w'
    have h1 := hasDerivAt_mul_apply (M := fun θ => T θ * Y) (N := fun θ => (T θ)ᴴ)
      (hasDerivAt_mul_apply (M := T) (N := fun _ => Y) (N' := 0) hTd
        (fun i j => (hasDerivAt_const _ _ : HasDerivAt _ ((0 : Op d L) i j) _)))
      (hasDerivAt_conjTranspose_apply hTd) w w'
    refine h1.congr_deriv ?_
    rw [hT0, charge_conjTranspose, hA, neg_charge, Ring.lie_def]
    simp [sub_eq_add_neg]
  ext w w'
  have h1 := hasDerivAt_linear_apply 𝓛 (Y := fun θ => diagAct (R θ) X) (key X) w w'
  have h2 := key (𝓛 X) w w'
  have : (fun θ => 𝓛 (diagAct (R θ) X) w w') = fun θ => diagAct (R θ) (𝓛 X) w w' :=
    funext fun θ => by rw [hcov]
  rw [this] at h1
  exact h1.unique h2

/-- The one-parameter family `1 + (cos θ - 1) P + sin θ A`. -/
def rot (P A : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  1 + ((Real.cos θ - 1 : ℝ) : ℂ) • P + ((Real.sin θ : ℝ) : ℂ) • A

theorem rot_zero (P A : Matrix (Fin d) (Fin d) ℂ) : rot P A 0 = 1 := by
  simp [rot]

theorem hasDerivAt_rot (P A : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    HasDerivAt (fun θ => rot P A θ a b) (A a b) 0 := by
  have h1 := (((Real.hasDerivAt_cos 0).sub_const 1).ofReal_comp).mul_const (P a b)
  have h2 := ((Real.hasDerivAt_sin 0).ofReal_comp).mul_const (A a b)
  have h := ((hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℂ) a b)).add h1).add h2
  convert h using 1
  · funext θ
    simp [rot]
  · simp

theorem rot_unitary {P A : Matrix (Fin d) (Fin d) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hA : Aᴴ = -A) (hAA : A * A = -P) (hPA : P * A = A) (hAP : A * P = A) (θ : ℝ) :
    (rot P A θ)ᴴ * rot P A θ = 1 := by
  set c : ℂ := ((Real.cos θ - 1 : ℝ) : ℂ) with hc
  set s : ℂ := ((Real.sin θ : ℝ) : ℂ) with hs
  have hcc : star c = c := Complex.conj_ofReal _
  have hss : star s = s := Complex.conj_ofReal _
  have hcs : 2 * c + c ^ 2 + s ^ 2 = 0 := by
    have : (2 * (Real.cos θ - 1) + (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 : ℝ) = 0 := by
      linear_combination Real.cos_sq_add_sin_sq θ
    rw [hc, hs]
    exact_mod_cast this
  have hR : rot P A θ = 1 + c • P + s • A := rfl
  have hRh : (rot P A θ)ᴴ = 1 + c • P - s • A := by
    rw [hR, conjTranspose_add, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_smul, hcc, hss, hP, hA, smul_neg, ← sub_eq_add_neg]
  rw [hRh, hR]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hPP, hAA, hPA, hAP]
  have h0 : (2 * c + c ^ 2 + s ^ 2) • P = 0 := by rw [hcs, zero_smul]
  linear_combination (norm := module) h0

theorem bracket_add_left (A B X : Op d L) : ⁅A + B, X⁆ = ⁅A, X⁆ + ⁅B, X⁆ := by
  simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add]
  abel

theorem bracket_smul_left (c : ℂ) (A X : Op d L) : ⁅c • A, X⁆ = c • ⁅A, X⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Infinitesimal covariance under the total charge of a one-site matrix. -/
def LieCov (𝓛 : Op d L →ₗ[ℂ] Op d L) (g : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ X : Op d L, 𝓛 ⁅charge L g, X⁆ = ⁅charge L g, 𝓛 X⁆

theorem LieCov.add {𝓛 : Op d L →ₗ[ℂ] Op d L} {g g' : Matrix (Fin d) (Fin d) ℂ}
    (h : LieCov 𝓛 g) (h' : LieCov 𝓛 g') : LieCov 𝓛 (g + g') := by
  intro X
  rw [charge_add, bracket_add_left, bracket_add_left, map_add, h, h']

theorem LieCov.smul {𝓛 : Op d L →ₗ[ℂ] Op d L} {g : Matrix (Fin d) (Fin d) ℂ} (c : ℂ)
    (h : LieCov 𝓛 g) : LieCov 𝓛 (c • g) := by
  intro X
  rw [charge_smul, bracket_smul_left, bracket_smul_left, map_smul, h]

theorem lieCov_of_rot (hd : 0 < d) {𝓛 : Op d L →ₗ[ℂ] Op d L}
    (hcov : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ X : Op d L,
      𝓛 (diagAct U X) = diagAct U (𝓛 X))
    {P A : Matrix (Fin d) (Fin d) ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hA : Aᴴ = -A) (hAA : A * A = -P) (hPA : P * A = A) (hAP : A * P = A) : LieCov 𝓛 A :=
  lie_of_family 𝓛 (rot P A) (rot_zero P A) A hA (hasDerivAt_rot P A) (fun θ X => by
    rw [diagAct_eq_conjU, diagAct_eq_conjU]
    exact covariant_unitary hd 𝓛 hcov (rot_unitary hP hPP hA hAA hPA hAP θ) X)

/-- Infinitesimal covariance under the total charge of every matrix unit. -/
theorem lieCov_unit (hd : 0 < d) {𝓛 : Op d L →ₗ[ℂ] Op d L}
    (hcov : ∀ U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ, ∀ X : Op d L,
      𝓛 (diagAct U X) = diagAct U (𝓛 X)) (a b : Fin d) : LieCov 𝓛 (unit a b) := by
  by_cases hab : a = b
  · subst hab
    have h : LieCov 𝓛 (Complex.I • unit a a) := by
      refine lieCov_of_rot hd hcov (P := unit a a) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [unit_conjTranspose]
      · simp [unit_mul_unit]
      · rw [conjTranspose_smul, unit_conjTranspose, show star Complex.I = -Complex.I from
          Complex.conj_I, neg_smul]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
        simp [unit_mul_unit]
      · rw [Matrix.mul_smul]; simp [unit_mul_unit]
      · rw [Matrix.smul_mul]; simp [unit_mul_unit]
    have h' := h.smul (-Complex.I)
    rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h'
  · have hba : b ≠ a := Ne.symm hab
    have h2 : LieCov 𝓛 (unit b a - unit a b) := by
      refine lieCov_of_rot hd hcov (P := unit a a + unit b b) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [conjTranspose_add, unit_conjTranspose, unit_conjTranspose]
      · simp [Matrix.add_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
      · rw [conjTranspose_sub, unit_conjTranspose, unit_conjTranspose, neg_sub]
      · simp [Matrix.sub_mul, Matrix.mul_sub, unit_mul_unit, hab, hba]
        abel
      · simp [Matrix.add_mul, Matrix.mul_sub, unit_mul_unit, hab, hba]
      · simp [Matrix.sub_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
        abel
    have h3 : LieCov 𝓛 (Complex.I • (unit a b + unit b a)) := by
      refine lieCov_of_rot hd hcov (P := unit a a + unit b b) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [conjTranspose_add, unit_conjTranspose, unit_conjTranspose]
      · simp [Matrix.add_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
      · rw [conjTranspose_smul, conjTranspose_add, unit_conjTranspose, unit_conjTranspose,
          add_comm (unit b a)]
        simp
        abel
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
        simp [Matrix.add_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
      · rw [Matrix.mul_smul]
        simp [Matrix.add_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
      · rw [Matrix.smul_mul]
        simp [Matrix.add_mul, Matrix.mul_add, unit_mul_unit, hab, hba]
        abel
    have h := (h2.smul (-1 / 2 : ℂ)).add (h3.smul (-Complex.I / 2))
    have e : (-1 / 2 : ℂ) • (unit b a - unit a b) + (-Complex.I / 2) • (Complex.I • (unit a b +
        unit b a)) = unit a b := by
      rw [smul_smul, show -Complex.I / 2 * Complex.I = 1 / 2 by
        rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]; ring]
      module
    rwa [e] at h

/-! ### The Casimir identity on diagonal operators -/

theorem bracket_smul_right (c : ℂ) (A X : Op d L) : ⁅A, c • X⁆ = c • ⁅A, X⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem bracket_sum_right {ι : Type*} (A : Op d L) (s : Finset ι) (f : ι → Op d L) :
    ⁅A, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅A, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem bracket_sub_right (A X Y : Op d L) : ⁅A, X - Y⁆ = ⁅A, X⁆ - ⁅A, Y⁆ := by
  simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem mat_bracket_smul_right (c : ℂ) (A X : Matrix (Fin d) (Fin d) ℂ) :
    ⁅A, c • X⁆ = c • ⁅A, X⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem siteOp_diagonal' (y : Fin L) (v : Fin d → ℂ) :
    (siteOp y (diagonal v) : Op d L) = diagonal fun w => v (w y) := by
  ext w w'
  rw [siteOp_apply, diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (calc w = Function.update w y (w y) := (Function.update_eq_self y w).symm
        _ = Function.update w y (w' y) := by rw [h2]
        _ = w' := h1.symm) h
    · rfl
    · rfl

theorem charge_lie_diagonal_apply (A : Matrix (Fin d) (Fin d) ℂ) (z : Config d L → ℂ)
    (u u' : Config d L) :
    ⁅(charge L A : Op d L), diagonal z⁆ u u' = charge L A u u' * (z u' - z u) := by
  rw [Ring.lie_def, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

theorem siteOp_update_left_mul (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin L) (w : Config d L)
    (c : Fin d) (z : Config d L → ℂ) :
    siteOp y A (Function.update w x c) w * (z w - z (Function.update w x c)) =
      if y = x then A c (w x) * (z w - z (Function.update w x c)) else 0 := by
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, siteOp_apply, Function.update_self, ite_eq_left]
    rw [Function.update_idem, Function.update_eq_self]
  · rw [ite_eq_right hyx]
    by_cases hc : c = w x
    · rw [hc, Function.update_eq_self, sub_self, mul_zero]
    · rw [siteOp_apply, ite_eq_right, zero_mul]
      intro h
      have := congrFun h x
      rw [Function.update_of_ne (Ne.symm hyx), Function.update_self] at this
      exact hc this.symm

theorem siteOp_update_right_mul (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin L) (w : Config d L)
    (c : Fin d) (z : Config d L → ℂ) :
    siteOp y A w (Function.update w x c) * (z (Function.update w x c) - z w) =
      if y = x then A (w x) c * (z (Function.update w x c) - z w) else 0 := by
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, siteOp_apply, Function.update_self, ite_eq_left rfl]
  · rw [ite_eq_right hyx]
    by_cases hc : c = w x
    · rw [hc, Function.update_eq_self, sub_self, mul_zero]
    · rw [siteOp_apply, ite_eq_right, zero_mul]
      intro h
      have := congrFun h x
      rw [Function.update_of_ne (Ne.symm hyx), Function.update_self] at this
      exact hc this

/-- The diagonal entries of a double commutator of a diagonal operator with total charges. -/
theorem double_lie_diagonal_apply (A B : Matrix (Fin d) (Fin d) ℂ) (z : Config d L → ℂ)
    (w : Config d L) :
    ⁅(charge L B : Op d L), ⁅(charge L A : Op d L), diagonal z⁆⁆ w w =
      ∑ x, ∑ c, (B (w x) c * A c (w x) + A (w x) c * B c (w x)) *
        (z w - z (Function.update w x c)) := by
  have hM1 : ∀ x c, ⁅(charge L A : Op d L), diagonal z⁆ (Function.update w x c) w =
      A c (w x) * (z w - z (Function.update w x c)) := by
    intro x c
    rw [charge_lie_diagonal_apply]
    unfold charge
    rw [Matrix.sum_apply, Finset.sum_mul]
    simp only [siteOp_update_left_mul]
    rw [Finset.sum_ite_eq']
    simp
  have hM2 : ∀ x c, ⁅(charge L A : Op d L), diagonal z⁆ w (Function.update w x c) =
      A (w x) c * (z (Function.update w x c) - z w) := by
    intro x c
    rw [charge_lie_diagonal_apply]
    unfold charge
    rw [Matrix.sum_apply, Finset.sum_mul]
    simp only [siteOp_update_right_mul]
    rw [Finset.sum_ite_eq']
    simp
  rw [Ring.lie_def (charge L B : Op d L), Matrix.sub_apply]
  conv_lhs => rw [show (charge L B : Op d L) = ∑ x, siteOp x B from rfl]
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, Matrix.sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [siteOp_mul_apply, mul_siteOp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hM1, hM2]
  ring

theorem sum_unit_pair (p r : Fin d) :
    ∑ a, ∑ b, (unit a b p r * unit b a r p + unit b a p r * unit a b r p) = 2 := by
  simp only [unit_apply, Finset.sum_add_distrib]
  have h1 : ∀ a b : Fin d, ((if p = a ∧ r = b then (1 : ℂ) else 0) *
      if r = b ∧ p = a then 1 else 0) = if a = p ∧ b = r then 1 else 0 := by
    intro a b
    by_cases h : a = p ∧ b = r
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩, zero_mul]
  have h2 : ∀ a b : Fin d, ((if p = b ∧ r = a then (1 : ℂ) else 0) *
      if r = a ∧ p = b then 1 else 0) = if a = r ∧ b = p then 1 else 0 := by
    intro a b
    by_cases h : a = r ∧ b = p
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.symm, h'.1.symm⟩, zero_mul]
  simp only [ite_and]
  norm_num

/-- The one-site Casimir identity `Σ_{a,b} [E_ab, [E_ba, diag p]] = 2d diag p` for `Σ p = 0`. -/
theorem sum_double_lie_unit (p : Fin d → ℂ) (hp : ∑ a, p a = 0) :
    ∑ a : Fin d, ∑ b : Fin d, ⁅unit a b, ⁅unit b a, diagonal p⁆⁆ = (2 * d : ℂ) • diagonal p := by
  have e : ∀ a b : Fin d, ⁅unit a b, ⁅unit b a, diagonal p⁆⁆ =
      (p a - p b) • unit a a + (p b - p a) • unit b b := by
    intro a b
    rw [lie_unit_diagonal, mat_bracket_smul_right, lie_unit_unit, smul_sub, sub_eq_add_neg,
      ← neg_smul, neg_sub]
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => (p b - p a) • unit b b)]
  have h : ∀ a : Fin d, ∑ b, (p a - p b) • unit a a = ((d : ℂ) * p a) • unit a a := by
    intro a
    rw [← Finset.sum_smul, Finset.sum_sub_distrib, hp, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_zero]
  simp only [h, diagonal_eq_sum_unit, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul]
  congr 1
  ring

/-- **The Casimir identity.** If `𝓛` is infinitesimally covariant and `Z = 𝓛 p_{x₀}` is
diagonal for a traceless diagonal `p`, then the diagonal `z` of `Z` satisfies
`d z(w) = Σ_x Σ_c (z(w) - z(w with colour c at x))`. -/
theorem casimir_identity {𝓛 : Op d L →ₗ[ℂ] Op d L}
    (hlie : ∀ a b : Fin d, LieCov 𝓛 (unit a b)) (p : Fin d → ℂ) (hp : ∑ a, p a = 0)
    (x₀ : Fin L) (hZ : (𝓛 (siteOp x₀ (diagonal p))).IsDiag) (w : Config d L) :
    (d : ℂ) * 𝓛 (siteOp x₀ (diagonal p)) w w =
      ∑ x, ∑ c, (𝓛 (siteOp x₀ (diagonal p)) w w -
        𝓛 (siteOp x₀ (diagonal p)) (Function.update w x c) (Function.update w x c)) := by
  set Z := 𝓛 (siteOp x₀ (diagonal p)) with hZdef
  set z : Config d L → ℂ := fun w => Z w w with hz
  have hZz : Z = diagonal z := hZ.diagonal_diag.symm
  have h1 : ∀ a b : Fin d, 𝓛 (siteOp x₀ ⁅unit a b, ⁅unit b a, diagonal p⁆⁆) =
      ⁅(charge L (unit a b) : Op d L), ⁅(charge L (unit b a) : Op d L), Z⁆⁆ := by
    intro a b
    rw [← charge_lie_siteOp, ← charge_lie_siteOp, hlie a b, hlie b a]
  have h2 : (2 * d : ℂ) • Z = ∑ a, ∑ b,
      ⁅(charge L (unit a b) : Op d L), ⁅(charge L (unit b a) : Op d L), Z⁆⁆ := by
    simp only [← h1, ← map_sum, ← siteOp_sum, sum_double_lie_unit p hp, siteOp_smul, map_smul]
    rfl
  have h3 := congrFun (congrFun h2 w) w
  rw [Matrix.smul_apply, Matrix.sum_apply] at h3
  simp only [Matrix.sum_apply] at h3
  rw [hZz] at h3
  simp only [double_lie_diagonal_apply, diagonal_apply_eq, smul_eq_mul] at h3
  have h4 : ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin L, ∑ c : Fin d,
      (unit a b (w x) c * unit b a c (w x) + unit b a (w x) c * unit a b c (w x)) *
        (z w - z (Function.update w x c)) =
      ∑ x : Fin L, ∑ c : Fin d, 2 * (z w - z (Function.update w x c)) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← Finset.sum_mul]
    rw [sum_unit_pair]
  rw [h4] at h3
  simp only [← Finset.mul_sum] at h3
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have := h3
  rw [mul_assoc] at this
  exact mul_left_cancel₀ h2ne this

/-! ### Functions of the configuration that satisfy the Casimir identity -/

/-- `(P_x f)(w) = Σ_c (f(w) - f(w with colour c at x))`: `d` times the part of `f` that is not
averaged over the colour at the site `x`. -/
def resid (x : Fin L) (f : Config d L → ℂ) (w : Config d L) : ℂ :=
  ∑ c, (f w - f (Function.update w x c))

theorem resid_update (x : Fin L) (f : Config d L → ℂ) (w : Config d L) (c : Fin d) :
    resid x f (Function.update w x c) = (d : ℂ) * f (Function.update w x c) -
      ∑ c', f (Function.update w x c') := by
  unfold resid
  simp only [Function.update_idem, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem resid_eq (x : Fin L) (f : Config d L → ℂ) (w : Config d L) :
    resid x f w = (d : ℂ) * f w - ∑ c', f (Function.update w x c') := by
  have := resid_update x f w (w x)
  rwa [Function.update_eq_self] at this

theorem resid_resid (x : Fin L) (f : Config d L → ℂ) (w : Config d L) :
    resid x (resid x f) w = (d : ℂ) * resid x f w := by
  rw [resid_eq x (resid x f), resid_eq x f]
  simp only [resid_update, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  ring

theorem resid_comm {x y : Fin L} (hxy : x ≠ y) (f : Config d L → ℂ) (w : Config d L) :
    resid x (resid y f) w = resid y (resid x f) w := by
  simp only [resid, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Function.update_comm hxy]
  ring

theorem resid_const_mul (x : Fin L) (a : ℂ) (f : Config d L → ℂ) (w : Config d L) :
    resid x (fun w => a * f w) w = a * resid x f w := by
  simp only [resid, Finset.mul_sum, mul_sub]

theorem resid_sum {ι : Type*} (x : Fin L) (s : Finset ι) (g : ι → Config d L → ℂ)
    (w : Config d L) : resid x (fun w => ∑ i ∈ s, g i w) w = ∑ i ∈ s, resid x (g i) w := by
  simp only [resid, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem sum_update_swap (x : Fin L) (F : Config d L → Config d L → ℂ) :
    ∑ w, ∑ c, F w (Function.update w x c) = ∑ w, ∑ c, F (Function.update w x c) w := by
  rw [← Fintype.sum_prod_type' (f := fun w c => F w (Function.update w x c)),
    ← Fintype.sum_prod_type' (f := fun w c => F (Function.update w x c) w)]
  rw [← Equiv.sum_comp (resamplePerm x) (fun p => F p.1 (Function.update p.1 x p.2))]
  refine Fintype.sum_congr _ _ fun p => ?_
  change F (Function.update p.1 x p.2) (Function.update (Function.update p.1 x p.2) x (p.1 x)) = _
  rw [Function.update_idem, Function.update_eq_self]

theorem resid_selfAdjoint (x : Fin L) (u v : Config d L → ℂ) :
    ∑ w, conj (u w) * resid x v w = ∑ w, conj (resid x u w) * v w := by
  simp only [resid, Finset.mul_sum, map_sum, Finset.sum_mul, map_sub, mul_sub, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  exact sum_update_swap x fun a b => conj (u a) * v b

theorem sum_conj_mul_self (f : Config d L → ℂ) :
    ∑ w, conj (f w) * f w = ((∑ w, Complex.normSq (f w) : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun w _ => (Complex.normSq_eq_conj_mul_self).symm

theorem resid_inner_re_nonneg (hd : 0 < d) (x : Fin L) (u : Config d L → ℂ) :
    0 ≤ (∑ w, conj (u w) * resid x u w).re ∧
      ((∑ w, conj (u w) * resid x u w).re = 0 → ∀ w, resid x u w = 0) := by
  have h1 : ∑ w, conj (resid x u w) * resid x u w =
      (d : ℂ) * ∑ w, conj (u w) * resid x u w := by
    rw [← resid_selfAdjoint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [resid_resid]
    ring
  rw [sum_conj_mul_self] at h1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, show ((d : ℕ) : ℂ) = ((d : ℝ) : ℂ) from (Complex.ofReal_natCast d).symm,
    Complex.re_ofReal_mul] at h2
  have hnn : 0 ≤ ∑ w, Complex.normSq (resid x u w) :=
    Finset.sum_nonneg fun w _ => Complex.normSq_nonneg _
  refine ⟨?_, fun h0 w => ?_⟩
  · nlinarith
  · rw [h0, mul_zero] at h2
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => Complex.normSq_nonneg _).1 h2 w
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this

/-- The Casimir identity forces `P_x P_y z = 0` for `x ≠ y`. -/
theorem resid_resid_eq_zero (hd : 0 < d) (z : Config d L → ℂ)
    (hz : ∀ w, (d : ℂ) * z w = ∑ x, resid x z w) {x y : Fin L} (hxy : x ≠ y) (w : Config d L) :
    resid x (resid y z) w = 0 := by
  set W := resid y z with hW
  have hsum : ∀ w, ∑ x' ∈ Finset.univ.erase y, resid x' W w = 0 := by
    intro w
    have hz' : (fun w => (d : ℂ) * z w) = fun w => ∑ x', resid x' z w := funext hz
    have h1 := congrArg (fun f => resid y f w) hz'
    simp only [resid_const_mul, resid_sum] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), resid_resid] at h1
    have h2 : ∑ x' ∈ Finset.univ.erase y, resid y (resid x' z) w =
        ∑ x' ∈ Finset.univ.erase y, resid x' W w :=
      Finset.sum_congr rfl fun x' hx' => resid_comm (Finset.ne_of_mem_erase hx').symm z w
    rw [h2] at h1
    linear_combination -h1
  have h3 : ∑ x' ∈ Finset.univ.erase y, (∑ w, conj (W w) * resid x' W w).re = 0 := by
    rw [← Complex.re_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero, Complex.zero_re]
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
    (resid_inner_re_nonneg hd x' W).1).1 h3 x (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ _⟩)
  exact (resid_inner_re_nonneg hd x W).2 h4 w

theorem invariant_of_resid (hd : 0 < d) {f : Config d L → ℂ} {x : Fin L}
    (hf : ∀ w, resid x f w = 0) (w : Config d L) (c : Fin d) :
    f (Function.update w x c) = f w := by
  have h1 := hf (Function.update w x c)
  have h2 := hf w
  rw [resid_update] at h1
  rw [resid_eq] at h2
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_left_cancel₀ hd' (by linear_combination h1 - h2)

theorem eq_of_invariant {f : Config d L → ℂ} {y : Fin L}
    (hf : ∀ x, x ≠ y → ∀ w c, f (Function.update w x c) = f w) (w w' : Config d L) :
    f w = f (Function.update w' y (w y)) := by
  have key : ∀ S : Finset (Fin L), y ∉ S → f w = f (S.piecewise w' w) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hy
      rw [Finset.piecewise_insert, hf a (fun h => hy (h ▸ Finset.mem_insert_self a S))]
      exact ih fun h => hy (Finset.mem_insert_of_mem h)
  have h := key (Finset.univ.erase y) (Finset.notMem_erase y _)
  rw [h]
  congr 1
  funext j
  by_cases hj : j = y
  · subst hj
    rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.notMem_erase j _), Function.update_self]
  · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩),
      Function.update_of_ne hj]

/-- **Single-site form.** A function `z` of the configuration with
`d z(w) = Σ_x Σ_c (z(w) - z(w with colour c at x))` is a sum of one-site functions with zero
colour sum. -/
theorem single_site_form (hd : 0 < d) (z : Config d L → ℂ)
    (hz : ∀ w, (d : ℂ) * z w = ∑ x, resid x z w) :
    ∃ v : Fin L → Fin d → ℂ, (∀ y, ∑ c, v y c = 0) ∧ ∀ w, z w = ∑ y, v y (w y) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set w₀ : Config d L := fun _ => ⟨0, hd⟩
  refine ⟨fun y c => resid y z (Function.update w₀ y c) / d, fun y => ?_, fun w => ?_⟩
  · rw [← Finset.sum_div]
    simp only [resid_update, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, zero_div]
  · have h1 : ∀ y, resid y z w = resid y z (Function.update w₀ y (w y)) := fun y =>
      eq_of_invariant (fun x hxy w c => invariant_of_resid hd
        (fun w => resid_resid_eq_zero hd z hz hxy w) w c) w w₀
    rw [← Finset.sum_div, ← mul_div_cancel_left₀ (z w) hd', hz]
    exact congrArg (· / (d : ℂ)) (Finset.sum_congr rfl fun y _ => h1 y)

/-! ### From one charge to all one-site matrices -/

theorem diagonal_eq_sum_siteOp (v : Fin L → Fin d → ℂ) :
    (diagonal fun w : Config d L => ∑ y, v y (w y)) = ∑ y, siteOp y (diagonal (v y)) := by
  simp only [siteOp_diagonal']
  ext w w'
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [diagonal_apply]
  split_ifs <;> simp

/-- For a diagonal `p` with `𝓛 p_{x₀} = Σ_y (diag v_y)_y`:
`(p_b - p_a) 𝓛 (E_bb - E_aa)_{x₀} = Σ_y (v_y(b) - v_y(a)) (E_bb - E_aa)_y`. -/
theorem propagate {𝓛 : Op d L →ₗ[ℂ] Op d L} (hlie : ∀ a b : Fin d, LieCov 𝓛 (unit a b))
    (p : Fin d → ℂ) (x₀ : Fin L) (v : Fin L → Fin d → ℂ)
    (hv : 𝓛 (siteOp x₀ (diagonal p)) = ∑ y, siteOp y (diagonal (v y))) (a b : Fin d) :
    (p b - p a) • 𝓛 (siteOp x₀ (unit b b - unit a a)) =
      ∑ y, (v y b - v y a) • siteOp y (unit b b - unit a a) := by
  have h1 : 𝓛 ⁅(charge L (unit b a) : Op d L), ⁅(charge L (unit a b) : Op d L),
      siteOp x₀ (diagonal p)⁆⁆ = ⁅(charge L (unit b a) : Op d L),
        ⁅(charge L (unit a b) : Op d L), 𝓛 (siteOp x₀ (diagonal p))⁆⁆ := by
    rw [hlie b a, hlie a b]
  rw [charge_lie_siteOp, charge_lie_siteOp, lie_unit_diagonal, mat_bracket_smul_right,
    lie_unit_unit, siteOp_smul, map_smul, hv, bracket_sum_right, bracket_sum_right] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [charge_lie_siteOp, charge_lie_siteOp, lie_unit_diagonal, mat_bracket_smul_right,
    lie_unit_unit, siteOp_smul]

theorem lie_unit_diff {e f : Fin d} (hef : e ≠ f) :
    ⁅unit e f, unit f f - unit e e⁆ = (2 : ℂ) • unit e f := by
  simp [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, unit_mul_unit, hef.symm]
  module

theorem diagonal_indicator_sub (a b : Fin d) :
    diagonal (fun c => (if c = b then (1 : ℂ) else 0) - if c = a then 1 else 0) =
      unit b b - unit a a := by
  ext i j
  simp only [diagonal_apply, Matrix.sub_apply, unit_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]
    split_ifs <;> simp_all

/-- **One charge determines all.** If `𝓛` is infinitesimally covariant and `𝓛 q_{x₀}` is
diagonal for one nonzero traceless diagonal `q`, then there are `μ_y` with
`𝓛 g_{x₀} = Σ_y μ_y g_y` for every traceless one-site matrix `g`. -/
theorem exists_rates (hd : 0 < d) {𝓛 : Op d L →ₗ[ℂ] Op d L}
    (hlie : ∀ a b : Fin d, LieCov 𝓛 (unit a b)) (lam : Fin d → ℂ) (hlam0 : lam ≠ 0)
    (hlam : ∑ a, lam a = 0) (x₀ : Fin L) (hZ : (𝓛 (siteOp x₀ (diagonal lam))).IsDiag) :
    ∃ μ : Fin L → ℂ, ∀ g : Matrix (Fin d) (Fin d) ℂ, trace g = 0 →
      𝓛 (siteOp x₀ g) = ∑ y, μ y • siteOp y g := by
  -- the single-site form of `𝓛 q_{x₀}`
  obtain ⟨v, -, hv⟩ := single_site_form hd (fun w => 𝓛 (siteOp x₀ (diagonal lam)) w w)
    (fun w => casimir_identity hlie lam hlam x₀ hZ w)
  have hZv : 𝓛 (siteOp x₀ (diagonal lam)) = ∑ y, siteOp y (diagonal (v y)) := by
    rw [← diagonal_eq_sum_siteOp, ← hZ.diagonal_diag]
    congr 1
    funext w
    exact hv w
  -- two colours with different charges
  obtain ⟨a, b, hab⟩ : ∃ a b, lam a ≠ lam b := by
    by_contra h
    push Not at h
    apply hlam0
    funext c
    have h1 : ∑ a, lam a = (d : ℂ) * lam c := by
      rw [Finset.sum_congr rfl fun a _ => h a c, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hlam] at h1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_eq_zero.1 h1.symm).resolve_left hd'
  have hba : lam b - lam a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  set μ : Fin L → ℂ := fun y => (v y b - v y a) / (lam b - lam a) with hμ
  refine ⟨μ, ?_⟩
  -- the property to propagate
  set Good : Matrix (Fin d) (Fin d) ℂ → Prop :=
    fun g => 𝓛 (siteOp x₀ g) = ∑ y, μ y • siteOp y g with hGood
  have good_add : ∀ g g', Good g → Good g' → Good (g + g') := by
    intro g g' hg hg'
    simp only [hGood, siteOp_add, map_add, smul_add, Finset.sum_add_distrib] at hg hg' ⊢
    rw [hg, hg']
  have good_smul : ∀ (c : ℂ) g, Good g → Good (c • g) := by
    intro c g hg
    simp only [hGood, siteOp_smul, map_smul, smul_comm (μ _) c, ← Finset.smul_sum] at hg ⊢
    rw [hg]
  have good_sub : ∀ g g', Good g → Good g' → Good (g - g') := by
    intro g g' hg hg'
    rw [sub_eq_add_neg, ← neg_one_smul ℂ g']
    exact good_add _ _ hg (good_smul _ _ hg')
  have good_zero : Good 0 := by
    simp only [hGood, siteOp_zero, map_zero, smul_zero, Finset.sum_const_zero]
  have good_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Matrix (Fin d) (Fin d) ℂ),
      (∀ i ∈ s, Good (g i)) → Good (∑ i ∈ s, g i) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using good_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact good_add _ _ (hg i (Finset.mem_insert_self i s))
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  -- the first difference of projectors
  have hgood_ba : Good (unit b b - unit a a) := by
    have h := propagate hlie lam x₀ v hZv a b
    show _ = _
    apply smul_right_injective _ hba
    simp only
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, hμ, mul_div_cancel₀ _ hba]
  -- all differences `E_cc - E_aa`
  set p' : Fin d → ℂ := fun c => (if c = b then (1 : ℂ) else 0) - if c = a then 1 else 0
    with hp'
  have hp'a : p' a = -1 := by simp [hp', hne]
  have hgood_ca : ∀ c, Good (unit c c - unit a a) := by
    intro c
    by_cases hca : c = a
    · rw [hca, sub_self]; exact good_zero
    have hv' : 𝓛 (siteOp x₀ (diagonal p')) =
        ∑ y, siteOp y (diagonal fun e => μ y * p' e) := by
      rw [diagonal_indicator_sub, hgood_ba]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show (fun e => μ y * p' e) = μ y • p' from rfl, diagonal_smul, siteOp_smul,
        diagonal_indicator_sub]
    have h := propagate hlie p' x₀ _ hv' a c
    have hpc : p' c - p' a ≠ 0 := by
      rw [hp'a]
      simp only [hp', hca, ite_false]
      split_ifs <;> norm_num
    show _ = _
    apply smul_right_injective _ hpc
    simp only
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    congr 1
    ring
  -- off-diagonal matrix units
  have hgood_ef : ∀ e f, e ≠ f → Good (unit e f) := by
    intro e f hef
    have hh : Good (unit f f - unit e e) := by
      have := good_sub _ _ (hgood_ca f) (hgood_ca e)
      rwa [sub_sub_sub_cancel_right] at this
    have h := hlie e f (siteOp x₀ (unit f f - unit e e))
    rw [charge_lie_siteOp, lie_unit_diff hef, siteOp_smul, map_smul] at h
    rw [show (𝓛 (siteOp x₀ (unit f f - unit e e))) = _ from hh, bracket_sum_right] at h
    show _ = _
    apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
    simp only
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bracket_smul_right, charge_lie_siteOp, lie_unit_diff hef, siteOp_smul, smul_comm]
  -- every traceless matrix
  intro g hg
  have hdecomp : g = ∑ e, ∑ f, g e f • (if e = f then unit e e - unit a a else unit e f) := by
    have h1 : ∑ e, ∑ f, g e f • (if e = f then unit e e - unit a a else unit e f) =
        ∑ e, ∑ f, g e f • unit e f - (∑ e, g e e) • unit a a := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
        ← Finset.sum_erase_add (s := Finset.univ) (f := fun f => g e f • unit e f)
          (Finset.mem_univ e)]
      rw [ite_eq_left rfl, smul_sub]
      rw [Finset.sum_congr rfl fun f hf => by
        rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hf))]]
      abel
    rw [h1, ← matrix_eq_sum_unit, show ∑ e, g e e = trace g from rfl, hg, zero_smul, sub_zero]
  rw [hdecomp]
  refine good_sum _ _ fun e _ => good_sum _ _ fun f _ => good_smul _ _ ?_
  split_ifs with hef
  · exact hgood_ca e
  · exact hgood_ef e f hef

/-! ### Exponentials of continuous linear maps -/

section Exp

variable {𝕂 : Type*} [RCLike 𝕂] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
theorem clm_smul_apply (c : 𝕂) (A : E →L[𝕂] E) (u : E) : (c • A) u = c • A u := rfl

omit [CompleteSpace E] in
theorem clm_smul_pow_apply (c : 𝕂) (A : E →L[𝕂] E) (n : ℕ) (u : E) :
    ((c • A) ^ n) u = c ^ n • (A ^ n) u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have e1 : ((c • A) ^ (n + 1)) u = ((c • A) ^ n) ((c • A) u) := by
      rw [pow_succ, mul_apply_eq_comp]
    have e2 : (A ^ (n + 1)) u = (A ^ n) (A u) := by rw [pow_succ, mul_apply_eq_comp]
    rw [e1, e2, clm_smul_apply, map_smul, ih, smul_smul, ← pow_succ']

theorem exp_smul_hasSum (A : E →L[𝕂] E) (t : 𝕂) (x : E) :
    HasSum (fun n : ℕ => ((n.factorial : 𝕂)⁻¹ * t ^ n) • (A ^ n) x)
      (NormedSpace.exp (t • A) x) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := 𝕂) (t • A)).hasSum
  have e : NormedSpace.exp (t • A) = ∑' n : ℕ, ((n.factorial : 𝕂)⁻¹) • (t • A) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum 𝕂) _
  rw [← e] at h
  have h2 := h.mapL (ContinuousLinearMap.apply 𝕂 E x)
  convert h2 using 1
  · funext n
    change _ = ((n.factorial : 𝕂)⁻¹) • ((t • A) ^ n : E →L[𝕂] E) x
    rw [clm_smul_pow_apply, smul_smul]
  · rfl

theorem hasDerivAt_exp_smul_apply (A : E →L[𝕂] E) (t : 𝕂) (x : E) :
    HasDerivAt (fun s : 𝕂 => NormedSpace.exp (s • A) x) (A (NormedSpace.exp (t • A) x)) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := 𝕂) A t
  exact (ContinuousLinearMap.apply 𝕂 E x).hasFDerivAt.comp_hasDerivAt t h1

omit [CompleteSpace E] in
theorem exp_zero_smul_apply (A : E →L[𝕂] E) (x : E) :
    NormedSpace.exp ((0 : 𝕂) • A) x = x := by
  rw [show NormedSpace.exp ((0 : 𝕂) • A) = 1 from
    (congrArg NormedSpace.exp (zero_smul 𝕂 A)).trans NormedSpace.exp_zero]
  rfl

end Exp

/-! ### The semigroup of a linear map of the operators -/

/-- A linear map of the operators in coordinates. -/
def linE (𝓛 : Op d L →ₗ[ℂ] Op d L) : Crd d L →L[ℂ] Crd d L :=
  LinearMap.toContinuousLinearMap
    (opEquiv.toLinearMap ∘ₗ 𝓛 ∘ₗ opEquiv.symm.toLinearMap)

theorem linE_apply (𝓛 : Op d L →ₗ[ℂ] Op d L) (X : Op d L) :
    linE 𝓛 (opEquiv X) = opEquiv (𝓛 X) := by
  simp [linE]

theorem linE_pow_apply (𝓛 : Op d L →ₗ[ℂ] Op d L) (n : ℕ) (X : Op d L) :
    (linE 𝓛 ^ n) (opEquiv X) = opEquiv ((𝓛 ^ n) X) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, linE_apply, ih, pow_succ, mul_apply_eq_comp]

theorem linEvolution_eq (𝓛 : Op d L →ₗ[ℂ] Op d L) (t : ℝ) (X : Op d L) :
    linEvolution 𝓛 t X = opEquiv.symm (NormedSpace.exp ((t : ℂ) • linE 𝓛) (opEquiv X)) := by
  have h := (exp_smul_hasSum (linE 𝓛) (t : ℂ) (opEquiv X)).mapL
    (LinearMap.toContinuousLinearMap (opEquiv (d := d) (L := L)).symm.toLinearMap)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_smul,
    linE_pow_apply, LinearEquiv.symm_apply_apply] at h
  refine Eq.trans ?_ h.tsum_eq
  unfold linEvolution
  congr 1
  funext n
  congr 1
  push_cast
  ring

theorem linEvolution_zero (𝓛 : Op d L →ₗ[ℂ] Op d L) (X : Op d L) : linEvolution 𝓛 0 X = X := by
  rw [linEvolution_eq, Complex.ofReal_zero, exp_zero_smul_apply, LinearEquiv.symm_apply_apply]

theorem hasDerivAt_linEvolution_apply (𝓛 : Op d L →ₗ[ℂ] Op d L) (X : Op d L) (t : ℝ)
    (w w' : Config d L) :
    HasDerivAt (fun s => linEvolution 𝓛 s X w w') (𝓛 (linEvolution 𝓛 t X) w w') t := by
  have h1 := hasDerivAt_exp_smul_apply (linE 𝓛) (t : ℂ) (opEquiv X)
  have h2 := (EuclideanSpace.proj (𝕜 := ℂ) (w, w')).hasFDerivAt.comp_hasDerivAt (t : ℂ) h1
  have h3 := HasDerivAt.scomp t h2 (Complex.ofRealCLM.hasDerivAt (x := t))
  simp only [linEvolution_eq]
  convert h3 using 1
  · rfl
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]
  change _ = (linE 𝓛 (NormedSpace.exp ((t : ℂ) • linE 𝓛) (opEquiv X))) (w, w')
  rw [← LinearEquiv.apply_symm_apply opEquiv (NormedSpace.exp ((t : ℂ) • linE 𝓛) (opEquiv X)),
    linE_apply]
  rfl

/-- A unital semigroup has a generator that annihilates the identity. -/
theorem linear_one_eq_zero (𝓛 : Op d L →ₗ[ℂ] Op d L)
    (hunit : ∀ t : ℝ, 0 ≤ t → linEvolution 𝓛 t 1 = 1) : 𝓛 1 = 0 := by
  ext w w'
  have h1 := hasDerivAt_linEvolution_apply 𝓛 1 0 w w'
  rw [linEvolution_zero] at h1
  have h2 : HasDerivWithinAt (fun s => linEvolution 𝓛 s 1 w w') 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) ((1 : Op d L) w w')).congr ?_ ?_
    · intro s hs; rw [hunit s hs]
    · rw [hunit 0 le_rfl]
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1.hasDerivWithinAt h2

/-- A function that is nonnegative for `t ≥ 0` and vanishes at `0` has a nonnegative derivative
there. -/
theorem deriv_nonneg_of_nonneg {f : ℝ → ℂ} {D : ℂ} (hf : HasDerivAt f D 0) (h0 : f 0 = 0)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) : 0 ≤ D := by
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf).tendsto_slope_zero_right
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf).tendsto_slope_zero_right
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, zero_add, h0,
    Complex.zero_re, Complex.zero_im, sub_zero, smul_eq_mul] at hre him
  rw [Complex.le_def]
  constructor
  · refine ge_of_tendsto hre ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (Complex.le_def.1 (hnn t (le_of_lt ht))).1
  · have h0' : Filter.Tendsto (fun t : ℝ => t⁻¹ * (f t).im) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← (Complex.le_def.1 (hnn t (le_of_lt ht))).2]
      simp
    exact (tendsto_nhds_unique him h0').symm.trans rfl

/-! ### Translation invariance -/

theorem translate_eq_relabel (X : Op d L) : translate X = relabel (finRotate L) X := rfl

theorem translate_siteOp (y : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) :
    translate (siteOp y A : Op d L) = siteOp (finRotate L y) A := by
  rw [translate_eq_relabel, relabel_siteOp]

theorem translate_sum_smul_siteOp (μ : Fin L → ℂ) (f : Fin L → Fin L)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    translate (∑ y, μ y • (siteOp (f y) A : Op d L)) =
      ∑ y, μ y • siteOp (finRotate L (f y)) A := by
  rw [translate_eq_relabel, relabel_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [relabel_smul, relabel_siteOp]

theorem iterate_translate_siteOp (n : ℕ) (y : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) :
    translate^[n] (siteOp y A : Op d L) = siteOp ((finRotate L)^[n] y) A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, translate_siteOp,
      Function.iterate_succ_apply' (finRotate L)]

theorem iterate_translate_sum (n : ℕ) (μ : Fin L → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    translate^[n] (∑ y, μ y • (siteOp y A : Op d L)) =
      ∑ y, μ y • siteOp ((finRotate L)^[n] y) A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, translate_sum_smul_siteOp]
    simp only [Function.iterate_succ_apply' (finRotate L)]

theorem linear_iterate_translate {𝓛 : Op d L →ₗ[ℂ] Op d L}
    (htr : ∀ X : Op d L, 𝓛 (translate X) = translate (𝓛 X)) (n : ℕ) (X : Op d L) :
    𝓛 (translate^[n] X) = translate^[n] (𝓛 X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', htr, ih, Function.iterate_succ_apply']

theorem iterate_finRotate {m : ℕ} (n : ℕ) (y : Fin (m + 1)) :
    (finRotate (m + 1))^[n] y = y + (n : Fin (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply, Nat.cast_succ, add_assoc]

/-- The rates at `x₀` give the rates at every site. -/
theorem rates_all_sites {m : ℕ} {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)}
    (htr : ∀ X : Op d (m + 1), 𝓛 (translate X) = translate (𝓛 X)) (x₀ : Fin (m + 1))
    (μ : Fin (m + 1) → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : 𝓛 (siteOp x₀ A) = ∑ y, μ y • siteOp y A) (x : Fin (m + 1)) :
    𝓛 (siteOp x A) = ∑ δ, μ (x₀ + δ) • siteOp (x + δ) A := by
  set n := (x - x₀).val with hn
  have hnx : ((n : ℕ) : Fin (m + 1)) = x - x₀ := Fin.cast_val_eq_self _
  have hx : (finRotate (m + 1))^[n] x₀ = x := by
    rw [iterate_finRotate, hnx]
    abel
  rw [← hx, ← iterate_translate_siteOp, linear_iterate_translate htr, hA,
    iterate_translate_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft x₀)
    (fun y => μ y • (siteOp ((finRotate (m + 1))^[n] y) A : Op d (m + 1)))]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Equiv.coe_addLeft, iterate_finRotate, iterate_finRotate, hnx]
  beta_reduce
  congr 2
  abel

theorem siteOp_apply_self (y : Fin L) (A : Matrix (Fin d) (Fin d) ℂ) (w : Config d L) :
    (siteOp y A : Op d L) w w = A (w y) (w y) := by
  rw [siteOp_apply, ite_eq_left (Function.update_eq_self y w).symm]

/-- `Σ_y c_y = 0` from `𝓛 Q = 0`. -/
theorem rates_sum_zero {m : ℕ} {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)} (lam : Fin d → ℂ)
    (hlam0 : lam ≠ 0) (c : Fin (m + 1) → ℂ)
    (hall : ∀ x, 𝓛 (siteOp x (diagonal lam)) = ∑ δ, c δ • siteOp (x + δ) (diagonal lam))
    (hQ : 𝓛 (charge (m + 1) (diagonal lam)) = 0) : ∑ δ, c δ = 0 := by
  have h1 : 𝓛 (charge (m + 1) (diagonal lam)) =
      (∑ δ, c δ) • (charge (m + 1) (diagonal lam) : Op d (m + 1)) := by
    unfold charge
    rw [map_sum, Finset.sum_smul]
    simp only [hall]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.smul_sum]
    exact Equiv.sum_comp (Equiv.addRight δ)
      (fun x => c δ • (siteOp x (diagonal lam) : Op d (m + 1)))
  rw [hQ] at h1
  obtain ⟨a, ha⟩ : ∃ a, lam a ≠ 0 := by
    by_contra h
    push Not at h
    exact hlam0 (funext h)
  have h2 := congrFun (congrFun h1 (fun _ => a)) (fun _ => a)
  unfold charge at h2
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.sum_apply, siteOp_apply_self,
    diagonal_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul] at h2
  have h3 : ((m + 1 : ℕ) : ℂ) * lam a ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) ha
  exact (mul_eq_zero.1 h2.symm).resolve_right h3

/-- The rates `c_y`, `y ≠ 0`, are nonnegative: `e^{t𝓛}` is positive and unital. -/
theorem rate_nonneg {m : ℕ} (hd : 2 ≤ d) {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)}
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ X : Op d (m + 1), X.PosSemidef → (linEvolution 𝓛 t X).PosSemidef)
    (h1 : 𝓛 1 = 0) (x₀ : Fin (m + 1)) (c : Fin (m + 1) → ℂ) (hc0 : ∑ δ, c δ = 0)
    (hall : ∀ g : Matrix (Fin d) (Fin d) ℂ, trace g = 0 →
      𝓛 (siteOp x₀ g) = ∑ δ, c δ • siteOp (x₀ + δ) g)
    (δ : Fin (m + 1)) (hδ : δ ≠ 0) : 0 ≤ c δ := by
  set α : Fin d := ⟨0, by omega⟩
  set β : Fin d := ⟨1, by omega⟩
  have hβα : β ≠ α := by simp [α, β, Fin.ext_iff]
  set ω : Config d (m + 1) := Function.update (fun _ => β) (x₀ + δ) α with hω
  have hω' : ∀ δ', ω (x₀ + δ') = if δ' = δ then α else β := by
    intro δ'
    by_cases h : δ' = δ
    · rw [h, hω, Function.update_self, ite_eq_left rfl]
    · rw [hω, Function.update_of_ne (fun e => h (add_left_cancel e)), ite_eq_right h]
  have hπ : unit α α = diagonal fun e => if e = α then (1 : ℂ) else 0 := by
    ext i j
    simp only [unit_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  set X : Op d (m + 1) := siteOp x₀ (unit α α) with hX
  have hXpsd : X.PosSemidef := by
    rw [hX, hπ, siteOp_diagonal']
    refine PosSemidef.diagonal fun w => ?_
    split_ifs <;> simp
  set g : Matrix (Fin d) (Fin d) ℂ := unit α α - (1 / (d : ℂ)) • 1 with hg
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hgt : trace g = 0 := by
    rw [hg, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      one_div, inv_mul_cancel₀ hd', sub_eq_zero]
    unfold trace
    rw [Finset.sum_eq_single α]
    · simp [unit_apply]
    · intro b _ hb; simp [unit_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hXg : X = siteOp x₀ g + (1 / (d : ℂ)) • (1 : Op d (m + 1)) := by
    rw [hX, hg, siteOp_sub, siteOp_smul, siteOp_one]
    abel
  have hLX : 𝓛 X = ∑ δ', c δ' • siteOp (x₀ + δ') g := by
    rw [hXg, map_add, map_smul, h1, smul_zero, add_zero, hall g hgt]
  have hD : 𝓛 X ω ω = c δ := by
    rw [hLX, Matrix.sum_apply]
    simp only [Matrix.smul_apply, siteOp_apply_self, hω', smul_eq_mul, hg, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, unit_apply]
    have : ∀ δ', c δ' * ((if (if δ' = δ then α else β) = α ∧ (if δ' = δ then α else β) = α
        then (1 : ℂ) else 0) - 1 / (d : ℂ) * 1) = (if δ' = δ then c δ' else 0) - c δ' / d := by
      intro δ'
      by_cases h : δ' = δ
      · simp [h]; ring
      · simp [h, hβα]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_div, hc0, zero_div, sub_zero]
  have hder := hasDerivAt_linEvolution_apply 𝓛 X 0 ω ω
  rw [linEvolution_zero, hD] at hder
  refine deriv_nonneg_of_nonneg hder ?_ fun t ht => (hpos t ht X hXpsd).diag_nonneg
  rw [linEvolution_zero, hX, siteOp_apply_self, unit_apply, ite_eq_right]
  rintro ⟨h, -⟩
  have hx₀ : ω x₀ = β := by
    have := hω' 0
    rwa [add_zero, ite_eq_right (Ne.symm hδ)] at this
  exact hβα (hx₀.symm.trans h)

/-! ### The continuous-time random walk on the ring -/

section Walk

variable {m : ℕ}

/-- The generator `(C a)(x) = Σ_y c_y a(x - y)` of the continuous-time random walk on the ring
with jump rates `c_y`. -/
def walkGen (c : Fin (m + 1) → ℝ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a x => ∑ y, c y * a (x - y)
      map_add' := by
        intro a b
        funext x
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring }

theorem walkGen_apply (c : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℝ) (x : Fin (m + 1)) :
    walkGen c a x = ∑ y, c y * a (x - y) := rfl

/-- The point mass at `0`. -/
def delta0 : Fin (m + 1) → ℝ := fun x => if x = 0 then 1 else 0

/-- The transition kernel `K_t = e^{tC} δ_0` of the walk. -/
def walkKernel (c : Fin (m + 1) → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  NormedSpace.exp (t • walkGen c) delta0

theorem walkKernel_zero (c : Fin (m + 1) → ℝ) : walkKernel c 0 = delta0 :=
  exp_zero_smul_apply _ _

theorem hasDerivAt_walkKernel (c : Fin (m + 1) → ℝ) (t : ℝ) (x : Fin (m + 1)) :
    HasDerivAt (fun s => walkKernel c s x) (∑ y, c y * walkKernel c t (x - y)) t := by
  have h1 := hasDerivAt_exp_smul_apply (walkGen c) t delta0
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ)
    x).hasFDerivAt.comp_hasDerivAt t h1

theorem walkKernel_hasSum (c : Fin (m + 1) → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) • (walkGen c ^ k) delta0)
      (walkKernel c t) :=
  exp_smul_hasSum _ _ _

theorem sum_walkGen (c : Fin (m + 1) → ℝ) (hc : ∑ y, c y = 0) (a : Fin (m + 1) → ℝ) :
    ∑ x, walkGen c a x = 0 := by
  simp only [walkGen_apply]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ x, c y * a (x - y) = c y * ∑ x, a x := by
    intro y
    rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.subRight y) (fun x => c y * a x)
  simp only [this, ← Finset.sum_mul, hc, zero_mul]

/-- The kernel is a probability vector at every time. -/
theorem sum_walkKernel (c : Fin (m + 1) → ℝ) (hc : ∑ y, c y = 0) (t : ℝ) :
    ∑ x, walkKernel c t x = 1 := by
  set σ : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ x, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) x with hσ
  have hσa : ∀ a, σ a = ∑ x, a x := by
    intro a
    simp [hσ]
  have h := (walkKernel_hasSum c t).mapL σ
  have h2 : (fun k : ℕ => σ (((k.factorial : ℝ)⁻¹ * t ^ k) • (walkGen c ^ k) delta0)) =
      fun k => if k = 0 then 1 else 0 := by
    funext k
    rw [map_smul, smul_eq_mul]
    rcases k with _ | k
    · simp [hσa, delta0]
    · rw [show (walkGen c ^ (k + 1)) delta0 = walkGen c ((walkGen c ^ k) delta0) by
        rw [pow_succ', mul_apply_eq_comp], hσa, sum_walkGen c hc, mul_zero, ite_eq_right]
      exact Nat.succ_ne_zero k
  rw [h2] at h
  rw [← hσa]
  exact h.unique (hasSum_ite_eq 0 1)

/-- The kernel is nonnegative for `t ≥ 0`. -/
theorem walkKernel_nonneg (c : Fin (m + 1) → ℝ)
    (hpos : ∀ y : Fin (m + 1), y ≠ 0 → 0 ≤ c y) {t : ℝ} (ht : 0 ≤ t) (x : Fin (m + 1)) :
    0 ≤ walkKernel c t x := by
  set lam : ℝ := -c 0 with hlam
  set Cp : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := walkGen c + lam • 1 with hCp
  have hCp_apply : ∀ a x, Cp a x = ∑ y ∈ Finset.univ.erase 0, c y * a (x - y) := by
    intro a x
    simp only [hCp, add_apply, Pi.add_apply, walkGen_apply,
      clm_smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), sub_zero, hlam]
    ring
  have hCp_nonneg : ∀ a : Fin (m + 1) → ℝ, (∀ x, 0 ≤ a x) → ∀ x, 0 ≤ Cp a x := by
    intro a ha x
    rw [hCp_apply]
    exact Finset.sum_nonneg fun y hy => mul_nonneg (hpos y (Finset.ne_of_mem_erase hy)) (ha _)
  have hpow : ∀ k x, 0 ≤ (Cp ^ k) delta0 x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [pow_zero, one_apply_eq_self, delta0]
      split_ifs <;> norm_num
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp]
      exact hCp_nonneg _ ih x
  -- `t C = t Cp + (-(t λ)) 1`, and the two terms commute
  have hsplit : t • walkGen c =
      t • Cp + (-(t * lam)) • (1 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) := by
    rw [hCp, smul_add, smul_smul, add_assoc, ← add_smul, mul_comm, add_neg_cancel, zero_smul,
      add_zero]
  have hcomm : Commute (t • Cp) ((-(t * lam)) • (1 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))) :=
    (Commute.one_right _).smul_right _
  have hexp : NormedSpace.exp (t • walkGen c) =
      NormedSpace.exp (t • Cp) *
        NormedSpace.exp ((-(t * lam)) • (1 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))) := by
    rw [hsplit]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have hscal : NormedSpace.exp ((-(t * lam)) • (1 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))) =
      Real.exp (-(t * lam)) • (1 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Real.exp_eq_exp_ℝ]
  have hK : walkKernel c t x = Real.exp (-(t * lam)) * NormedSpace.exp (t • Cp) delta0 x := by
    unfold walkKernel
    rw [hexp, hscal, mul_apply_eq_comp, clm_smul_apply, one_apply_eq_self, map_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hK]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have h := (exp_smul_hasSum Cp t delta0).mapL
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) x)
  refine hasSum_le (fun k => ?_) hasSum_zero h
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht k)) (hpow k x)

end Walk

/-! ### The charge correlation is the transition kernel -/

section Kernel

variable {m : ℕ}

/-- `Φ a = Σ_x a(x) q_{x₀+x}`. -/
def chargeMap (x₀ : Fin (m + 1)) (q : Matrix (Fin d) (Fin d) ℂ) :
    (Fin (m + 1) → ℝ) →+ Op d (m + 1) :=
  AddMonoidHom.mk' (fun a => ∑ x, ((a x : ℝ) : ℂ) • siteOp (x₀ + x) q) (by
    intro a b
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib])

theorem chargeMap_apply (x₀ : Fin (m + 1)) (q : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin (m + 1) → ℝ) :
    chargeMap x₀ q a = ∑ x, ((a x : ℝ) : ℂ) • (siteOp (x₀ + x) q : Op d (m + 1)) := rfl

theorem continuous_chargeMap (x₀ : Fin (m + 1)) (q : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (chargeMap (d := d) x₀ q) := by
  change Continuous fun a : Fin (m + 1) → ℝ =>
    ∑ x, ((a x : ℝ) : ℂ) • (siteOp (x₀ + x) q : Op d (m + 1))
  exact continuous_finsetSum _ fun x _ =>
    (Complex.continuous_ofReal.comp (continuous_apply x)).smul continuous_const

theorem chargeMap_smul (x₀ : Fin (m + 1)) (q : Matrix (Fin d) (Fin d) ℂ) (r : ℝ)
    (a : Fin (m + 1) → ℝ) :
    chargeMap (d := d) x₀ q (r • a) = (r : ℂ) • chargeMap x₀ q a := by
  simp only [chargeMap_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]

theorem chargeMap_delta0 (x₀ : Fin (m + 1)) (q : Matrix (Fin d) (Fin d) ℂ) :
    chargeMap (d := d) x₀ q delta0 = siteOp x₀ q := by
  rw [chargeMap_apply, Finset.sum_eq_single 0]
  · simp [delta0]
  · intro x _ hx
    simp [delta0, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem chargeMap_walkGen {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)} (x₀ : Fin (m + 1))
    (q : Matrix (Fin d) (Fin d) ℂ) (c : Fin (m + 1) → ℝ)
    (h𝓛 : ∀ x, 𝓛 (siteOp x q) = ∑ δ, (c δ : ℂ) • siteOp (x + δ) q) (a : Fin (m + 1) → ℝ) :
    chargeMap x₀ q (walkGen c a) = 𝓛 (chargeMap x₀ q a) := by
  rw [chargeMap_apply, chargeMap_apply, map_sum]
  simp only [map_smul, h𝓛, walkGen_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, ← add_assoc, mul_comm]

theorem chargeMap_pow {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)} (x₀ : Fin (m + 1))
    (q : Matrix (Fin d) (Fin d) ℂ) (c : Fin (m + 1) → ℝ)
    (h𝓛 : ∀ x, 𝓛 (siteOp x q) = ∑ δ, (c δ : ℂ) • siteOp (x + δ) q) (k : ℕ)
    (a : Fin (m + 1) → ℝ) :
    chargeMap x₀ q ((walkGen c ^ k) a) = (𝓛 ^ k) (chargeMap x₀ q a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, chargeMap_walkGen x₀ q c h𝓛, ih, pow_succ',
      mul_apply_eq_comp]

/-- **The evolution of a charge is the random walk**: `e^{t𝓛} q_{x₀} = Σ_x K_t(x) q_{x₀+x}`. -/
theorem linEvolution_charge {𝓛 : Op d (m + 1) →ₗ[ℂ] Op d (m + 1)} (x₀ : Fin (m + 1))
    (q : Matrix (Fin d) (Fin d) ℂ) (c : Fin (m + 1) → ℝ)
    (h𝓛 : ∀ x, 𝓛 (siteOp x q) = ∑ δ, (c δ : ℂ) • siteOp (x + δ) q) (t : ℝ) :
    linEvolution 𝓛 t (siteOp x₀ q) = ∑ x, ((walkKernel c t x : ℝ) : ℂ) • siteOp (x₀ + x) q := by
  have h := (walkKernel_hasSum c t).map (chargeMap (d := d) x₀ q) (continuous_chargeMap x₀ q)
  simp only [Function.comp_def, chargeMap_smul, chargeMap_pow x₀ q c h𝓛, chargeMap_delta0] at h
  rw [← chargeMap_apply]
  refine Eq.trans ?_ h.tsum_eq
  unfold linEvolution
  congr 1
  funext k
  congr 2
  ring

end Kernel

/-! ### The theorem -/

theorem diagonal_ofReal_conj {q : Matrix (Fin d) (Fin d) ℂ} (hqd : q.IsDiag) (hqh : qᴴ = q) :
    q = diagonal fun a => ((q a a).re : ℂ) := by
  conv_lhs => rw [← hqd.diagonal_diag]
  congr 1
  funext a
  have h := congrFun (congrFun hqh a) a
  rw [conjTranspose_apply] at h
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- **Diagonal derivative forces a random walk** (thm:classical). -/
theorem classicalWalk : ClassicalWalk := by
  intro d L 𝓛 hd htr hpos hunit hcov hQ q hqd hqh hqt hq0 x₀ hZ
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := x₀.pos; omega⟩
  have hd0 : 0 < d := by omega
  have hlie := lieCov_unit hd0 hcov
  -- the charge is the diagonal matrix of a real function
  set lamR : Fin d → ℝ := fun a => (q a a).re with hlamR
  have hqeq : q = diagonal fun a => (lamR a : ℂ) := diagonal_ofReal_conj hqd hqh
  have hlamsum : ∑ a, lamR a = 0 := by
    have h := hqt
    rw [hqeq, trace_diagonal] at h
    exact_mod_cast h
  have hlam0 : lamR ≠ 0 := by
    intro h
    apply hq0
    rw [hqeq, h]
    ext i j
    simp [diagonal_apply]
  clear_value lamR
  subst hqeq
  set lam : Fin d → ℂ := fun a => (lamR a : ℂ) with hlam
  have hlamC0 : lam ≠ 0 := by
    intro h
    apply hlam0
    funext a
    have := congrFun h a
    simp only [hlam, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact this
  have hlamCsum : ∑ a, lam a = 0 := by
    simp only [hlam]
    exact_mod_cast hlamsum
  have hlamtr : trace (diagonal lam) = 0 := by rw [trace_diagonal]; exact hlamCsum
  have hlamH : (diagonal lam)ᴴ = diagonal lam := by
    rw [diagonal_conjTranspose]
    congr 1
  -- the rates
  obtain ⟨μ, hμ⟩ := exists_rates hd0 hlie lam hlamC0 hlamCsum x₀ hZ
  have hall : ∀ g : Matrix (Fin d) (Fin d) ℂ, trace g = 0 → ∀ x,
      𝓛 (siteOp x g) = ∑ δ, μ (x₀ + δ) • siteOp (x + δ) g :=
    fun g hg x => rates_all_sites htr x₀ μ g (hμ g hg) x
  have hsum : ∑ δ, μ (x₀ + δ) = 0 :=
    rates_sum_zero lam hlamC0 _ (hall _ hlamtr) (hQ _ hlamH hlamtr)
  have h1 := linear_one_eq_zero 𝓛 hunit
  have hnn : ∀ δ, δ ≠ 0 → 0 ≤ μ (x₀ + δ) := fun δ hδ =>
    rate_nonneg hd hpos h1 x₀ (fun δ => μ (x₀ + δ)) hsum (fun g hg => hall g hg x₀) δ hδ
  have him : ∀ δ, (μ (x₀ + δ)).im = 0 := by
    intro δ
    by_cases hδ : δ = 0
    · have h2 := congrArg Complex.im hsum
      rw [Complex.im_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Complex.zero_im] at h2
      rw [Finset.sum_eq_zero fun δ' hδ' =>
        (Complex.le_def.1 (hnn δ' (Finset.ne_of_mem_erase hδ'))).2.symm, add_zero] at h2
      rw [hδ]; exact h2
    · exact (Complex.le_def.1 (hnn δ hδ)).2.symm
  set c : Fin (m + 1) → ℝ := fun δ => (μ (x₀ + δ)).re with hcdef
  have hc : ∀ δ, μ (x₀ + δ) = (c δ : ℂ) := fun δ => Complex.ext rfl (by simp [him δ])
  have hcpos : ∀ y : Fin (m + 1), y ≠ 0 → 0 ≤ c y := fun y hy => (Complex.le_def.1 (hnn y hy)).1
  have hcsum : ∑ y, c y = 0 := by
    have h2 := congrArg Complex.re hsum
    rwa [Complex.re_sum, Complex.zero_re] at h2
  have hallc : ∀ g : Matrix (Fin d) (Fin d) ℂ, trace g = 0 → ∀ x,
      𝓛 (siteOp x g) = ∑ δ, (c δ : ℂ) • siteOp (x + δ) g := by
    intro g hg x
    rw [hall g hg x]
    simp only [hc]
  refine ⟨c, fun y hy => hcpos y (fun h => hy (by rw [h]; rfl)), hcsum, hallc, ?_, ?_⟩
  · -- the transition kernel
    refine ⟨walkKernel c, fun t x => ?_, fun x => ?_, hasDerivAt_walkKernel c,
      fun t ht x => walkKernel_nonneg c hcpos ht x, sum_walkKernel c hcsum⟩
    · rw [linEvolution_charge x₀ _ c (hallc _ hlamtr) t, Matrix.mul_sum, ntrace_sum]
      simp only [Matrix.mul_smul, ntrace_smul, hlam, siteOp_diagonal, ntrace_qd_mul_qd lamR hlamsum,
        add_right_inj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        susceptibility_diagonal]
      have hchi : (chiD lamR : ℂ) ≠ 0 := by
        have : 0 < chiD lamR := by
          unfold chiD
          obtain ⟨a, ha⟩ : ∃ a, lamR a ≠ 0 := by
            by_contra h
            push Not at h
            exact hlam0 (funext h)
          have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
          refine div_pos ?_ hd'
          exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
            (f := fun a => lamR a ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a))
        exact_mod_cast this.ne'
      rw [mul_div_assoc, div_self hchi, mul_one]
    · rw [walkKernel_zero]
      simp only [delta0, Fin.ext_iff, Fin.val_zero]
  · -- the Hamiltonian case
    intro H hH x
    have hdiag : (𝓛 (siteOp x (diagonal lam))).IsDiag := by
      rw [hallc _ hlamtr x]
      intro w w' hww'
      simp only [Matrix.sum_apply, Matrix.smul_apply, siteOp_diagonal', diagonal_apply_ne _ hww',
        smul_zero, Finset.sum_const_zero]
    have hzero : 𝓛 (siteOp x (diagonal lam)) = 0 := by
      ext w w'
      by_cases hww' : w = w'
      · subst hww'
        rw [hH, siteOp_diagonal', Matrix.smul_apply, Matrix.sub_apply, mul_diagonal,
          diagonal_mul, Matrix.zero_apply]
        ring_nf
      · exact hdiag hww'
    rw [hH] at hzero
    have := (smul_eq_zero.1 hzero).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.1 this

end Kpz.Noise
