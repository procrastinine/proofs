import Kpz.Experiment.TwistBound
import Kpz.Experiment.CountingLimit
import Kpz.Experiment.VolumeStep

/-!
# The counting cocycle at a complex counting field

lem:twomeas-limit (i), (ii) for the permutation chain on `Λ_N = [1-N, N]`, for a
complex counting field.  In the notation of this file `z = iλ`.

* `cutC q z` is `Δ_λ = e^{iλ q_0} h_{01} e^{-iλ q_0} - h_{01}` as a two-site matrix, and
  `twistDiffC q N z` is the same operator on `Λ_N` (`padded_twistDiffC`);
* `countingC q N z t` is `W_Λ(t) = e^{it(H_Λ+Δ_λ)} e^{-itH_Λ}` (`countingC_eq_exp`), with
  `W_Λ' = i W_Λ τ^Λ_s(Δ_λ)` (`countingC_deriv`);
* `norm_cutC_le`, `norm_cutC_le_two`: the bounds on `‖Δ_λ‖` of lem:twomeas-limit (i);
* `finiteTransferLaw_cexp_eq`, `finiteTransferLaw_cexp_le_cut`: `E e^{iλJ_Λ(t)} = τ(W_Λ(t))` and
  `|E e^{iλJ_Λ(t)}| ≤ e^{t‖Δ_λ‖}`;
* `compare_duhamel`, `countingC_volume_comparison`: the Duhamel formula of the proof of
  lem:twomeas-limit (ii), estimated with the operator norm on the two propagators and
  the Hilbert–Schmidt norm on the difference of the generators.
-/
noncomputable section
open Matrix Finset NormedSpace MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- `‖XY‖_HS ≤ ‖X‖ ‖Y‖_HS` (squared, unnormalized). -/
lemma hs_mul_left_le (X Y : Matrix ι ι ℂ) :
    (trace ((X * Y)ᴴ * (X * Y))).re ≤ ‖X‖ ^ 2 * (trace (Yᴴ * Y)).re := by
  rw [trace_adjoint_mul_re, trace_adjoint_mul_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let e : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm fun y => Y y x
  let v := (EuclideanSpace.equiv ι ℂ).symm (X *ᵥ e)
  have h := X.l2_opNorm_mulVec e
  have hv (y : ι) : v y = (X * Y) y x := by
    change (X *ᵥ fun y => Y y x) y = _
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have he (y : ι) : e y = Y y x := rfl
  have h₂ := pow_le_pow_left₀ (norm_nonneg v) h 2
  rw [mul_pow] at h₂
  simpa only [EuclideanSpace.norm_sq_eq, hv, he, Complex.sq_norm] using h₂

/-- `‖YZ‖_HS ≤ ‖Y‖_HS ‖Z‖` (squared, unnormalized). -/
lemma hs_mul_right_le (Y Z : Matrix ι ι ℂ) :
    (trace ((Y * Z)ᴴ * (Y * Z))).re ≤ ‖Z‖ ^ 2 * (trace (Yᴴ * Y)).re := by
  have h := hs_mul_left_le Zᴴ Yᴴ
  rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose Z, norm_star] at h
  rwa [Matrix.trace_mul_comm (Y * Z), Matrix.trace_mul_comm Y] at h

end General

variable {d : ℕ} [NeZero d]

/-! ### Operator norm against the normalized Hilbert–Schmidt norm -/

lemma nrmA_mul_left_le {r : ℕ} (X Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    nrmA (X * Y) ≤ ‖X‖ * nrmA Y := by
  unfold nrmA
  rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hs_mul_left_le X Y) (by positivity)

lemma nrmA_mul_right_le {r : ℕ} (Y Z : Matrix (Cfg d r) (Cfg d r) ℂ) :
    nrmA (Y * Z) ≤ nrmA Y * ‖Z‖ := by
  unfold nrmA
  rw [mul_comm, ← Real.sqrt_sq (norm_nonneg Z), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hs_mul_right_le Y Z) (by positivity)

lemma nrmA_one {r : ℕ} : nrmA (1 : Matrix (Cfg d r) (Cfg d r) ℂ) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold nrmA
  have hc : Fintype.card (Cfg d r) = d ^ r := by simp [Cfg]
  have hre : (((d ^ r : ℕ) : ℂ)).re = (d : ℝ) ^ r := by
    rw [Complex.natCast_re]; push_cast; rfl
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, hc, hre,
    div_self (pow_ne_zero _ hd), Real.sqrt_one]

/-- `‖X Y Z‖_HS ≤ ‖X‖ ‖Y‖_HS ‖Z‖` in `ℋ`. -/
lemma norm_emb_mul_le (b : ℤ) {L : ℕ} (X Y Z : Matrix (Cfg d L) (Cfg d L) ℂ) :
    ‖emb b L (X * Y * Z)‖ ≤ ‖X‖ * ‖emb b L Y‖ * ‖Z‖ := by
  rw [norm_emb, norm_emb]
  exact (nrmA_mul_right_le _ _).trans
    (mul_le_mul_of_nonneg_right (nrmA_mul_left_le _ _) (norm_nonneg _))

/-- The normalized Hilbert–Schmidt norm is at most the operator norm. -/
lemma norm_emb_le (b : ℤ) {L : ℕ} (Y : Matrix (Cfg d L) (Cfg d L) ℂ) : ‖emb b L Y‖ ≤ ‖Y‖ := by
  have h := nrmA_mul_left_le Y (1 : Matrix (Cfg d L) (Cfg d L) ℂ)
  rwa [Matrix.mul_one, nrmA_one, mul_one, ← norm_emb b] at h

/-! ### Padding as a `*`-homomorphism -/

/-- Padding `M ↦ M ⊗ 1` as a `*`-homomorphism. -/
def padStar {r L o : ℕ} (h : o + r ≤ L) (b : ℤ) :
    Matrix (Cfg d r) (Cfg d r) ℂ →⋆ₐ[ℂ] Matrix (Cfg d L) (Cfg d L) ℂ :=
  { AlgHom.ofLinearMap (padL d b L o r) (pad_identity h b) (padL_mul h b) with
    map_star' := fun X => pad_adjoint b X }

lemma padStar_apply {r L o : ℕ} (h : o + r ≤ L) (b : ℤ) (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padStar h b X = padL d b L o r X := rfl

/-- Padding does not increase the operator norm. -/
lemma norm_padL_le {r L o : ℕ} (h : o + r ≤ L) (b : ℤ) (X : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖padL d b L o r X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (padStar h b) X

/-! ### The local counting perturbation -/

omit [NeZero d] in
lemma rotC_loc {L : ℕ} (i : Fin L) (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    rotC (loc i q) z = loc i (rotC q z) := by
  symm; change locAlg i (exp _) = _
  calc _ = exp (locAlg i (z • q)) := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (locAlg i)
             (locAlg i).toLinearMap.continuous_of_finiteDimensional _
             ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin d) (Fin d) ℂ)).symm ▸
               edist_lt_top _ _)
       _ = _ := by rw [map_smul]; rfl

/-- `Δ_λ = e^{iλ q_0} h_{01} e^{-iλ q_0} - h_{01}` (lem:twomeas-limit), with `z = iλ`, as a two-site
matrix. -/
def cutC (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) : Matrix (Cfg d 2) (Cfg d 2) ℂ :=
  twistC (loc (0 : Fin 2) q) z (Psw 0 1) - Psw 0 1

/-- The counting perturbation `e^{zQ_L} H_Λ e^{-zQ_L} - H_Λ` on `Λ_N`. -/
def twistDiffC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ :=
  twistC (leftCharge q n) z (HI d (2 * n)) - HI d (2 * n)

/-- **lem:twomeas-limit (i)**: `e^{iλQ_L} H_Λ e^{-iλQ_L} = H_Λ + Δ_λ`. -/
theorem padded_twistDiffC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0 < n) (z : ℂ) (b : ℤ) :
    twistDiffC q n z = padL d b (2 * n) (n - 1) 2 (cutC q z) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi : i + 1 < 2 * (i + 1) := by omega
  have hL : i + 2 ≤ 2 * (i + 1) := by omega
  change twistC (prefixCharge q (2 * (i + 1)) (i + 1)) z _ - _ = _
  rw [prefix_twistC hi q z]
  simp only [twistC, rotC_loc, cutC, map_sub, padL_mul hL, Nat.succ_sub_one]
  rw [padL_loc hL b (0 : Fin 2) ⟨i, by omega⟩ (by simp),
    padL_loc hL b (0 : Fin 2) ⟨i, by omega⟩ (by simp),
    padL_Psw hL b (0 : Fin 2) 1 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp) (by simp)]

theorem emb_twistDiffC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0 < n) (z : ℂ) :
    emb (1 - (n : ℤ)) (2 * n) (twistDiffC q n z) = emb 0 2 (cutC q z) := by
  rw [padded_twistDiffC q n hn z (1 - (n : ℤ)), emb_padL (by omega)]
  congr 1; omega

omit [NeZero d] in
lemma twistDiffC_zero (q : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) : twistDiffC q 0 z = 0 := by
  have hA : leftCharge q 0 = 0 := by simp [leftCharge, prefixCharge]
  simp [twistDiffC, hA, twistC, rotC, NormedSpace.exp_zero]

/-- The perturbation on `Λ_N` is not larger than the two-site matrix `Δ_λ`. -/
lemma norm_twistDiffC_le (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) :
    ‖twistDiffC q n z‖ ≤ ‖cutC q z‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [twistDiffC_zero, norm_zero]; exact norm_nonneg _
  · rw [padded_twistDiffC q n hn z 0]
    exact norm_padL_le (by omega) 0 _

lemma Psw_two_mem_unitary :
    (Psw (d := d) (0 : Fin 2) 1) ∈ unitary (Matrix (Cfg d 2) (Cfg d 2) ℂ) := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Psw_conjTranspose hne,
    show Psw (d := d) (0 : Fin 2) 1 * Psw 0 1 = 1 from swap_mul_swap (siteMU_commutes hne)]
  exact ⟨rfl, rfl⟩

/-- **lem:twomeas-limit (i)**: `‖Δ_λ‖ ≤ 2|λ|‖q‖‖h‖e^{2|Im λ|‖q‖}` (`‖h‖ = 1`). -/
theorem norm_cutC_le {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (z : ℂ) :
    ‖cutC q z‖ ≤ 2 * ‖z‖ * ‖q‖ * Real.exp (2 * |z.re| * ‖q‖) := by
  have hP : ‖Psw (d := d) (0 : Fin 2) 1‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary Psw_two_mem_unitary).le
  have hg : ‖loc (0 : Fin 2) q‖ ≤ ‖q‖ := norm_loc_op_le _ _
  apply (norm_twistC_sub_le (loc_isHermitian _ hH) hP z).trans
  gcongr

/-- For a Hermitian `Q`, `e^{iuQ}` is unitary. -/
lemma rotC_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (u : ℝ) : rotC Q ((u : ℂ) * Complex.I) ∈ unitary (Matrix ι ι ℂ) := by
  change chargeRotation Q u ∈ _
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, rotation_adjoint hQ, rotation_inverse]
  exact ⟨by simpa using rotation_inverse Q (-u), rfl⟩

lemma neg_ofReal_mul_I (u : ℝ) : -((u : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

/-- **lem:twomeas-limit (i)**: `‖Δ_λ‖ ≤ 2‖h‖ = 2` for real `λ`. -/
theorem norm_cutC_le_two {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (u : ℝ) :
    ‖cutC q ((u : ℂ) * Complex.I)‖ ≤ 2 := by
  have hQ := loc_isHermitian (0 : Fin 2) hH
  have hP := CStarRing.norm_of_mem_unitary (Psw_two_mem_unitary (d := d))
  have h1 : ‖twistC (loc (0 : Fin 2) q) ((u : ℂ) * Complex.I) (Psw 0 1)‖ = 1 := by
    unfold twistC
    rw [neg_ofReal_mul_I, CStarRing.norm_mul_mem_unitary _ (rotC_mem_unitary hQ (-u)),
      CStarRing.norm_mem_unitary_mul _ (rotC_mem_unitary hQ u), hP]
  unfold cutC
  linarith [norm_sub_le (twistC (loc (0 : Fin 2) q) ((u : ℂ) * Complex.I) (Psw 0 1))
    (Psw (d := d) (0 : Fin 2) 1)]

/-! ### The finite-volume cocycle -/

/-- `W_Λ(t) = e^{iλQ_L} e^{itH_Λ} e^{-iλQ_L} e^{-itH_Λ}` on `Λ_N` (proof of lem:twomeas-limit), `z = iλ`. -/
def countingC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ :=
  twistC (leftCharge q n) z (spinUnitary d (2 * n) t) * spinUnitary d (2 * n) (-t)

/-- The twisted propagator `e^{is(H_Λ+Δ_λ)}`. -/
def twistedU (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (s : ℝ) :
    Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ :=
  exp (s • (Complex.I • (HI d (2 * n) + twistDiffC q n z)))

lemma twistedU_eq (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (s : ℝ) :
    twistedU q n z s = twistC (leftCharge q n) z (spinUnitary d (2 * n) s) := by
  unfold twistedU spinUnitary
  rw [twistC_exp]
  congr 1
  have h : twistC (leftCharge q n) z (HI d (2 * n)) = HI d (2 * n) + twistDiffC q n z := by
    simp [twistDiffC]
  calc s • (Complex.I • (HI d (2 * n) + twistDiffC q n z))
      = (s : ℂ) • (Complex.I • twistC (leftCharge q n) z (HI d (2 * n))) := by
        rw [Complex.coe_smul, h]
    _ = twistC (leftCharge q n) z ((s : ℂ) • (Complex.I • HI d (2 * n))) := by
        rw [twistC_smul, twistC_smul]
    _ = _ := by rw [Complex.coe_smul]

/-- **lem:twomeas-limit (i)**: `W_Λ(s) = e^{is(H_Λ+Δ_λ)} e^{-isH_Λ}`. -/
theorem countingC_eq_exp (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    countingC q n z t = twistedU q n z t * spinUnitary d (2 * n) (-t) := by
  rw [twistedU_eq]; rfl

lemma countingC_zero (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) : countingC q n z 0 = 1 := by
  simp only [countingC, neg_zero, spinUnitary_zero, twistC, Matrix.mul_one, rotC_inv]

/-- At a real counting field the cocycle is the unitary counting cocycle. -/
lemma countingC_real (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u t : ℝ) :
    countingC q n ((u : ℂ) * Complex.I) t = countingCocycle q n u t := by
  simp only [countingC, countingCocycle, twistAction, twistC, rotC, chargeRotation,
    Complex.ofReal_neg, neg_mul]

/-- **lem:twomeas-limit (i)**: `W_Λ' = i W_Λ τ^Λ_s(Δ_λ)`. -/
theorem countingC_deriv (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (s : ℝ) :
    HasDerivAt (countingC q n z)
      (Complex.I • (countingC q n z s * heisenberg s (twistDiffC q n z))) s := by
  let H := HI d (2 * n)
  let D := twistDiffC q n z
  let E := fun t : ℝ => exp (t • (Complex.I • (H + D)))
  let V := spinUnitary d (2 * n)
  have hp : HasDerivAt E (E s * (Complex.I • (H + D))) s := hasDerivAt_exp_smul_const _ s
  have h₀ : HasDerivAt V ((Complex.I • H) * V (-s)) (-s) := hasDerivAt_exp_smul_const' _ (-s)
  have hm : HasDerivAt (fun t => V (-t)) (-((Complex.I • H) * V (-s))) s := by
    apply (h₀.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
  have hw : countingC q n z = fun t => E t * V (-t) := funext (countingC_eq_exp q n z)
  rw [hw]
  apply (hp.mul hm).congr_deriv
  have hv : V (-s) * V s = 1 := by
    dsimp [V]; rw [← spinUnitary_add, neg_add_cancel, spinUnitary_zero]
  change E s * (Complex.I • (H + D)) * V (-s) + E s * (-((Complex.I • H) * V (-s))) =
    Complex.I • (E s * V (-s) * (V s * D * V (-s)))
  have hmul : E s * V (-s) * (V s * D * V (-s)) = E s * (D * V (-s)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V (-s)) (V s), hv, Matrix.one_mul]
  rw [hmul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
    smul_add, Matrix.mul_assoc]
  abel

/-- `W_Λ(s)^{-1} W_Λ(t) = e^{isH_Λ} e^{i(t-s)(H_Λ+Δ_λ)} e^{-itH_Λ}` (proof of lem:twomeas-limit). -/
def tailC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t s : ℝ) :
    Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ :=
  spinUnitary d (2 * n) s * twistedU q n z (t - s) * spinUnitary d (2 * n) (-t)

lemma tailC_zero (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    tailC q n z t 0 = countingC q n z t := by
  rw [tailC, spinUnitary_zero, Matrix.one_mul, sub_zero, countingC_eq_exp]

lemma tailC_self (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t : ℝ) :
    tailC q n z t t = 1 := by
  rw [tailC, sub_self, twistedU, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    ← spinUnitary_add, add_neg_cancel, spinUnitary_zero]

theorem tailC_deriv (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t s : ℝ) :
    HasDerivAt (tailC q n z t)
      (-(Complex.I • (heisenberg s (twistDiffC q n z) * tailC q n z t s))) s := by
  let H := HI d (2 * n)
  let D := twistDiffC q n z
  let E := twistedU q n z
  let V := spinUnitary d (2 * n)
  have hV : HasDerivAt V (V s * (Complex.I • H)) s := hasDerivAt_exp_smul_const _ s
  have h₀ : HasDerivAt E ((Complex.I • (H + D)) * E (t - s)) (t - s) :=
    hasDerivAt_exp_smul_const' _ (t - s)
  have hE : HasDerivAt (fun u => E (t - u)) (-((Complex.I • (H + D)) * E (t - s))) s := by
    apply (h₀.scomp s ((hasDerivAt_id s).const_sub t)).congr_deriv; exact neg_one_smul ℝ _
  have hprod := (hV.mul hE).mul_const (V (-t))
  have hw : tailC q n z t = fun u => V u * E (t - u) * V (-t) := rfl
  rw [hw]
  apply hprod.congr_deriv
  have hv : V (-s) * V s = 1 := by
    dsimp [V]; rw [← spinUnitary_add, neg_add_cancel, spinUnitary_zero]
  change (V s * (Complex.I • H) * E (t - s) + V s * (-((Complex.I • (H + D)) * E (t - s)))) * V (-t) =
    -(Complex.I • (V s * D * V (-s) * (V s * E (t - s) * V (-t))))
  have hmul : V s * D * V (-s) * (V s * E (t - s) * V (-t)) = V s * (D * (E (t - s) * V (-t))) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V (-s)) (V s), hv, Matrix.one_mul]
  rw [hmul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
    smul_add, Matrix.mul_assoc, Matrix.neg_mul]
  abel

/-- `‖e^{is(H_Λ+Δ_λ)}‖ ≤ e^{s‖Δ_λ‖}` (Grönwall, proof of lem:twomeas-limit). -/
theorem norm_twistedU_le (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖twistedU q n z s‖ ≤ Real.exp (s * ‖cutC q z‖) := by
  have h := norm_exp_perturb (A₀ := Complex.I • HI d (2 * n)) (B := Complex.I • twistDiffC q n z)
    (fun s => spinUnitary_mem_unitary (d := d) (L := 2 * n) s) hs
  rw [← smul_add, norm_smul, Complex.norm_I, one_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_twistDiffC_le q n z) hs))

/-- At a real counting field the twisted propagator is unitary. -/
theorem twistedU_real_mem_unitary {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (n : ℕ) (u s : ℝ) :
    twistedU q n ((u : ℂ) * Complex.I) s ∈ unitary (Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ) := by
  have hA := leftCharge_hermitian hH n
  rw [twistedU_eq, twistC, neg_ofReal_mul_I]
  exact mul_mem (mul_mem (rotC_mem_unitary hA u) (spinUnitary_mem_unitary s))
    (rotC_mem_unitary hA (-u))

lemma norm_countingC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (s : ℝ) :
    ‖countingC q n z s‖ = ‖twistedU q n z s‖ := by
  rw [countingC_eq_exp, CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary (-s))]

lemma norm_tailC (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (z : ℂ) (t s : ℝ) :
    ‖tailC q n z t s‖ = ‖twistedU q n z (t - s)‖ := by
  rw [tailC, CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary (-t)),
    CStarRing.norm_mem_unitary_mul _ (spinUnitary_mem_unitary s)]

/-! ### The characteristic function at a complex argument -/

/-- The vector of the identity in `ℋ`: `τ(X) = ⟨Ω, X⟩`. -/
def vac (d : ℕ) [NeZero d] : Hs d := emb 0 1 1

lemma emb_one_eq_vac {n : ℕ} (hn : 1 ≤ n) :
    emb (1 - (n : ℤ)) (2 * n) (1 : Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ) = vac d := by
  have hl : n - 1 + 1 ≤ 2 * n := by omega
  have h := emb_padL (d := d) (L := 2 * n) (r := 1) (o := n - 1) hl (1 - (n : ℤ))
    (1 : Matrix (Cfg d 1) (Cfg d 1) ℂ)
  rw [pad_identity hl, show 1 - (n : ℤ) + ((n - 1 : ℕ) : ℤ) = 0 by omega] at h
  exact h

lemma norm_vac : ‖vac d‖ = 1 := by
  rw [vac, norm_emb, nrmA_one]

/-- The normalized trace on `Λ_N` as an inner product in `ℋ`. -/
lemma inner_vac_emb {n : ℕ} (hn : 1 ≤ n) (Y : Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ) :
    ⟪vac d, emb (1 - (n : ℤ)) (2 * n) Y⟫_ℂ = trace Y / (Fintype.card (Cfg d (2 * n)) : ℂ) := by
  have hc : Fintype.card (Cfg d (2 * n)) = d ^ (2 * n) := by simp [Cfg]
  rw [← emb_one_eq_vac hn, inner_emb, hc]
  simp [div_eq_mul_inv, mul_comm]

/-- **lem:twomeas-limit (i)**: `E e^{iλJ_Λ(t)} = τ(e^{it(H_Λ+Δ_λ)} e^{-itH_Λ})` for
every complex `λ` (`z = iλ`). -/
theorem finiteTransferLaw_cexp_eq {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (N : ℕ) (z : ℂ)
    (t : ℝ) :
    ∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t =
      trace (twistedU q N z t * spinUnitary d (2 * N) (-t)) /
        (Fintype.card (Cfg d (2 * N)) : ℂ) := by
  rw [finiteTransferLaw, chargeLaw_cexp, spinUnitary_adjoint, neg_neg, ← countingC_eq_exp]
  rfl

/-- **lem:twomeas-limit (i)**: `|E e^{iλJ_Λ(t)}| ≤ e^{t‖Δ_λ‖}` for every complex
`λ`. -/
theorem finiteTransferLaw_cexp_le_cut {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (N : ℕ) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ j : ℝ, Complex.exp (z * j) ∂finiteTransferLaw hH N t‖ ≤ Real.exp (t * ‖cutC q z‖) := by
  rw [finiteTransferLaw_cexp_eq]
  apply (norm_trace_div_card_le _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary (-t))]
  exact norm_twistedU_le q N z ht

/-! ### Comparison of two volumes -/

/-- **Duhamel comparison** (proof of lem:twomeas-limit): if `W' = iWA`, `W(0) = 1` and `R' = -iBR`,
`R(t) = 1`, then `W(t) - R(0) = i∫_0^t W(s)(A(s) - B(s))R(s) ds`; with `‖W(s)‖ ≤ e^{sK}` and
`‖R(s)‖ ≤ e^{(t-s)K}` the Hilbert–Schmidt norm of the difference is at most
`e^{tK} ∫_0^t ‖A(s) - B(s)‖_HS ds`. -/
theorem compare_duhamel (b : ℤ) {L : ℕ} (W R A B : ℝ → Matrix (Cfg d L) (Cfg d L) ℂ) {t K : ℝ}
    (ht : 0 ≤ t)
    (hWd : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s)
    (hRd : ∀ s, HasDerivAt R (-(Complex.I • (B s * R s))) s)
    (hW0 : W 0 = 1) (hRt : R t = 1)
    (hWn : ∀ s ∈ Icc (0 : ℝ) t, ‖W s‖ ≤ Real.exp (s * K))
    (hRn : ∀ s ∈ Icc (0 : ℝ) t, ‖R s‖ ≤ Real.exp ((t - s) * K))
    (hA : Continuous A) (hB : Continuous B) :
    ‖emb b L (W t) - emb b L (R 0)‖ ≤
      Real.exp (t * K) * ∫ s in (0 : ℝ)..t, ‖emb b L (A s) - emb b L (B s)‖ := by
  let e := ((embL (d := d) b L).toContinuousLinearMap).restrictScalars ℝ
  let F := fun s : ℝ => e (W s * R s)
  let G := fun s : ℝ => e (Complex.I • (W s * (A s - B s) * R s))
  have hF (s : ℝ) : HasDerivAt F (G s) s := by
    have hder : HasDerivAt (fun r => W r * R r) (Complex.I • (W s * (A s - B s) * R s)) s := by
      apply ((hWd s).mul (hRd s)).congr_deriv
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        smul_sub, Matrix.mul_neg]
      abel
    exact e.hasFDerivAt.comp_hasDerivAt s hder
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun s => (hWd s).continuousAt
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun s => (hRd s).continuousAt
  have cG : Continuous G :=
    e.continuous.comp (((cW.mul (hA.sub hB)).mul cR).const_smul Complex.I)
  have ce : Continuous fun s => ‖emb b L (A s) - emb b L (B s)‖ := by
    have h : Continuous fun s => e (A s - B s) := e.continuous.comp (hA.sub hB)
    have h' : (fun s => ‖emb b L (A s) - emb b L (B s)‖) = fun s => ‖e (A s - B s)‖ := by
      funext s; rw [← emb_sub]; rfl
    rw [h']; exact h.norm
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    (cG.intervalIntegrable (μ := volume) 0 t)
  have hi := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := G) ht
  rw [heq] at hi
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      ‖G s‖ ≤ Real.exp (t * K) * ‖emb b L (A s) - emb b L (B s)‖ := by
    change ‖emb b L (Complex.I • (W s * (A s - B s) * R s))‖ ≤ _
    rw [emb_smul, norm_smul, Complex.norm_I, one_mul, ← emb_sub]
    refine (norm_emb_mul_le b _ _ _).trans ?_
    have hexp : Real.exp (t * K) = Real.exp (s * K) * Real.exp ((t - s) * K) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    calc ‖W s‖ * ‖emb b L (A s - B s)‖ * ‖R s‖
        ≤ Real.exp (s * K) * ‖emb b L (A s - B s)‖ * Real.exp ((t - s) * K) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hWn s hs) (norm_nonneg _)) (hRn s hs)
            (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = _ := by ring
  have hmono := intervalIntegral.integral_mono_on ht (cG.norm.intervalIntegrable (μ := volume) 0 t)
    ((ce.const_mul (Real.exp (t * K))).intervalIntegrable (μ := volume) 0 t) hG
  rw [intervalIntegral.integral_const_mul] at hmono
  have hval : F t - F 0 = emb b L (W t) - emb b L (R 0) := by
    change emb b L (W t * R t) - emb b L (W 0 * R 0) = _
    rw [hRt, hW0, Matrix.mul_one, Matrix.one_mul]
  rw [hval] at hi
  exact hi.trans hmono

lemma heisenberg_continuous {L : ℕ} (X : Matrix (Cfg d L) (Cfg d L) ℂ) :
    Continuous (fun s => heisenberg s X) := by
  have h : Continuous (spinUnitary d L) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_const (Complex.I • HI d L) s).continuousAt
  exact (h.mul continuous_const).mul (h.comp continuous_neg)

/-- **Volume comparison at a complex counting field** (proof of lem:twomeas-limit (ii)).  `K` is any exponential rate for the twisted propagators; `K = ‖Δ_λ‖` always
works, and `K = 0` at real `λ`. -/
theorem countingC_volume_comparison (q : Matrix (Fin d) (Fin d) ℂ) {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ m) (z : ℂ) {t K : ℝ} (ht : 0 ≤ t)
    (hK : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → ‖twistedU q k z r‖ ≤ Real.exp (r * K)) :
    ‖emb (1 - (n : ℤ)) (2 * n) (countingC q n z t) -
        emb (1 - (m : ℤ)) (2 * m) (countingC q m z t)‖ ≤
      Real.exp (t * K) * ∫ s in (0 : ℝ)..t,
        ‖UΛ (1 - (n : ℤ)) (2 * n) s (emb 0 2 (cutC q z)) -
          UΛ (1 - (m : ℤ)) (2 * m) s (emb 0 2 (cutC q z))‖ := by
  let b := (1 : ℤ) - (m : ℤ)
  have hL : m - n + 2 * n ≤ 2 * m := by omega
  let P := padL d b (2 * m) (m - n) (2 * n)
  let D := twistDiffC q n z
  have hb : b + ((m - n : ℕ) : ℤ) = 1 - (n : ℤ) := by dsimp [b]; omega
  have embed (Y : Matrix (Cfg d (2 * n)) (Cfg d (2 * n)) ℂ) :
      emb b (2 * m) (P Y) = emb (1 - (n : ℤ)) (2 * n) Y := by
    rw [show P = _ from rfl, emb_padL hL, hb]
  have dW (s : ℝ) : HasDerivAt (fun r => P (countingC q n z r))
      (Complex.I • (P (countingC q n z s) * P (heisenberg s D))) s := by
    let p := P.toContinuousLinearMap.restrictScalars ℝ
    apply (p.hasFDerivAt.comp_hasDerivAt s (countingC_deriv q n z s)).congr_deriv
    change P (Complex.I • (countingC q n z s * heisenberg s D)) = _
    rw [map_smul, padL_mul hL]
  have hWn : ∀ s ∈ Icc (0 : ℝ) t, ‖P (countingC q n z s)‖ ≤ Real.exp (s * K) := fun s hs =>
    (norm_padL_le hL b _).trans ((norm_countingC q n z s).le.trans (hK n s hs.1))
  have hRn : ∀ s ∈ Icc (0 : ℝ) t, ‖tailC q m z t s‖ ≤ Real.exp ((t - s) * K) := fun s hs =>
    (norm_tailC q m z t s).le.trans (hK m (t - s) (by linarith [hs.2]))
  have compare := compare_duhamel (d := d) b (fun s => P (countingC q n z s)) (tailC q m z t)
    (fun s => P (heisenberg s D)) (fun s => heisenberg s (twistDiffC q m z)) ht dW
    (tailC_deriv q m z t)
    (by rw [countingC_zero]; exact pad_identity hL b)
    (tailC_self q m z t) hWn hRn
    (P.continuous_of_finiteDimensional.comp (heisenberg_continuous D)) (heisenberg_continuous _)
  simp only [embed, tailC_zero] at compare
  simp only [← UΛ_emb_heisenberg] at compare
  simpa only [D, b, emb_twistDiffC q n hn, emb_twistDiffC q m (hn.trans_le hnm)] using compare

end Kpz.Experiment
