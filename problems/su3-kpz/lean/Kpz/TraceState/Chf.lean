import Kpz.TraceState.Local

/-! # Characteristic functions in the trace state (lem:chf)

Finite-volume form: operators are matrices on the chain of `L` sites, `τ` is the normalized trace
(`tau`) and `‖A‖₂ = τ(A*A)^{1/2}` (`n2`), the Hilbert--Schmidt norm divided by `d^{L/2}`. The
infinite-volume dynamics `τ_t` of the manuscript enters sec:singlet-gauss only through the
open-chain dynamics `τ^N_t` and their comparison, so (ii) is stated for the evolution `evo H t`
under any Hermitian `H`.

(i) `‖e^{iX} - e^{iX'}‖₂ ≤ ‖X - X'‖₂` and `|τ(U e^{iX} V) - τ(U e^{iX'} V)| ≤ ‖X - X'‖₂`
    (`n2_expI_sub_le`, `norm_tau_expI_sub_le`; more generally `‖e^{isX} - e^{isX'}‖ ≤ |s| ‖X - X'‖`,
    `norm_expI_sub_le`).
(ii) `|τ(e^{-iθB} τ_t(e^{iθB})) - τ(e^{-iθB'} τ_t(e^{iθB'}))| ≤ 2|θ| ‖B - B'‖₂`
    (`norm_tau_twist_sub_le`).
(iii) `|τ(e^{itH₁} e^{-itH}) - τ(e^{itH₂} e^{-itH})| ≤ |t| ‖H₁ - H₂‖₂` (`norm_tau_expI_pair_sub_le`).
(iv) Solutions of `W' = iWA(s)`, `W^♭' = iW^♭B(s)` with `W(0) = W^♭(0) = 1` are unitary and
    `‖W(t) - W^♭(t)‖ ≤ |∫_0^t ‖A(s) - B(s)‖ ds|` in the Hilbert--Schmidt norm
    (`cocycle_unitary`, `norm_sub_le_of_cocycle`). -/

noncomputable section
open Matrix

namespace Kpz.TraceState

open Kpz.Singlet (Op Config expI evo hs hs_nonneg)

variable {d L : ℕ}

/-- The norm `‖A‖₂ = τ(A* A)^{1/2}` of the trace state. -/
def n2 (A : Op d L) : ℝ := √(hs A / (d : ℝ) ^ L)

theorem n2_nonneg (A : Op d L) : 0 ≤ n2 A := Real.sqrt_nonneg _

/-- The derivative bound used for (iv) and (i): if `‖Φ'‖ ≤ g`, then
`‖Φ(t) - Φ(0)‖ ≤ |∫_0^t g|`. -/
theorem norm_sub_le_abs_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Φ φ : ℝ → E} {g : ℝ → ℝ} (hΦ : ∀ s, HasDerivAt Φ (φ s) s)
    (hφ : Continuous φ) (hg : Continuous g) (hb : ∀ s, ‖φ s‖ ≤ g s) (t : ℝ) :
    ‖Φ t - Φ 0‖ ≤ |∫ s in (0 : ℝ)..t, g s| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΦ s)
    (hφ.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall
    fun s => hb s) (hg.intervalIntegrable _ _)

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frob_unitary_mul {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (Z : Matrix ι ι ℂ) :
    ‖U * Z‖ = ‖Z‖ := by
  rw [Kpz.Singlet.frobenius_eq_sqrt, Kpz.Singlet.frobenius_eq_sqrt]
  congr 1
  unfold hs
  rw [Matrix.conjTranspose_mul, show Zᴴ * Uᴴ * (U * Z) = Zᴴ * (Uᴴ * U) * Z by
    simp only [Matrix.mul_assoc], hU, Matrix.mul_one]

theorem frob_mul_unitary {V : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (Z : Matrix ι ι ℂ) :
    ‖Z * V‖ = ‖Z‖ := by
  rw [Kpz.Singlet.frobenius_eq_sqrt, Kpz.Singlet.frobenius_eq_sqrt]
  congr 1
  unfold hs
  rw [Matrix.conjTranspose_mul, show Vᴴ * Zᴴ * (Z * V) = Vᴴ * (Zᴴ * Z * V) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hV,
    Matrix.mul_one]

theorem expI_unitary_left {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (t : ℝ) :
    (expI H t)ᴴ * expI H t = 1 := by
  rw [Kpz.Singlet.expI_conjTranspose hH, Kpz.Singlet.expI_neg_mul]

theorem expI_unitary_right {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (t : ℝ) :
    expI H t * (expI H t)ᴴ = 1 := by
  rw [Kpz.Singlet.expI_conjTranspose hH, Kpz.Singlet.expI_mul_neg]

/-- `|tr Z| ≤ ‖1‖ ‖Z‖` in the Hilbert--Schmidt norm. -/
theorem norm_trace_le (Z : Matrix ι ι ℂ) : ‖trace Z‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ * ‖Z‖ := by
  rcases eq_or_ne (trace Z) 0 with h | h
  · rw [h, norm_zero]; positivity
  set c : ℂ := (starRingEnd ℂ) (trace Z) / (‖trace Z‖ : ℂ) with hc
  have hn : (‖trace Z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h)
  have hcz : c * trace Z = ‖trace Z‖ := by
    rw [hc, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [sq, mul_div_assoc, div_self hn, mul_one]
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_conj]; simp [norm_ne_zero_iff.2 h]
  have key := Kpz.Singlet.abs_re_trace_le (1 : Matrix ι ι ℂ) (c • Z)
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, hcz,
    Complex.ofReal_re, norm_smul, hc1, one_mul] at key
  exact le_trans (le_abs_self _) key

theorem frob_one : ‖(1 : Matrix ι ι ℂ)‖ = √(Fintype.card ι : ℝ) := by
  rw [Kpz.Singlet.frobenius_eq_sqrt]
  congr 1
  unfold hs
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one]
  simp

/-- `‖e^{isX} - e^{isX'}‖ ≤ |s| ‖X - X'‖` (Hilbert--Schmidt norm). -/
theorem norm_expI_sub_le {X X' : Matrix ι ι ℂ} (hX : Xᴴ = X) (hX' : X'ᴴ = X') (s : ℝ) :
    ‖expI X s - expI X' s‖ ≤ |s| * ‖X - X'‖ := by
  set f : ℝ → Matrix ι ι ℂ := fun u => expI X u * expI X' (-u) with hf
  have hderiv : ∀ u, HasDerivAt f (expI X u * (Complex.I • (X - X')) * expI X' (-u)) u := by
    intro u
    have h := (Kpz.Singlet.hasDerivAt_expI X u).mul (Kpz.Singlet.hasDerivAt_expI_neg X' u)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc,
      Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hbound : ∀ u, ‖expI X u * (Complex.I • (X - X')) * expI X' (-u)‖ ≤ ‖X - X'‖ := by
    intro u
    rw [frob_mul_unitary (expI_unitary_right hX' _), frob_unitary_mul (expI_unitary_left hX _),
      Kpz.Singlet.norm_I_smul]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.univ) (fun u _ => (hderiv u).hasDerivWithinAt) (fun u _ => hbound u)
    convex_univ (Set.mem_univ 0) (Set.mem_univ s)
  have e : expI X s - expI X' s = (f s - f 0) * expI X' s := by
    simp only [hf, neg_zero, Kpz.Singlet.expI_zero, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc, Kpz.Singlet.expI_neg_mul, Matrix.one_mul]
  rw [e, frob_mul_unitary (expI_unitary_right hX' _)]
  rw [sub_zero, Real.norm_eq_abs] at hmvt
  linarith [mul_comm (‖X - X'‖) |s|]

end Frobenius

open scoped Matrix.Norms.Frobenius

theorem n2_eq (A : Op d L) : n2 A = ‖A‖ / √((d : ℝ) ^ L) := by
  unfold n2
  rw [Real.sqrt_div' _ (by positivity), Kpz.Singlet.frobenius_eq_sqrt]

theorem n2_le_of_norm_le {A B : Op d L} (h : ‖A‖ ≤ ‖B‖) : n2 A ≤ n2 B := by
  rw [n2_eq, n2_eq]; exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem n2_smul_le (c : ℝ) (A : Op d L) : n2 ((c : ℂ) • A) = |c| * n2 A := by
  rw [n2_eq, n2_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]

/-- `|τ(Z)| ≤ ‖Z‖₂`. -/
theorem norm_tau_le (hd : 0 < d) (Z : Op d L) : ‖tau Z‖ ≤ n2 Z := by
  unfold tau
  rw [n2_eq, norm_div, norm_pow, Complex.norm_natCast]
  have h1 := norm_trace_le Z
  rw [frob_one] at h1
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  push_cast at h1
  have hpos : (0 : ℝ) < (d : ℝ) ^ L := by positivity
  have hs : √((d : ℝ) ^ L) * √((d : ℝ) ^ L) = (d : ℝ) ^ L := Real.mul_self_sqrt hpos.le
  have hs0 : 0 < √((d : ℝ) ^ L) := Real.sqrt_pos.2 hpos
  rw [div_le_div_iff₀ hpos hs0]
  calc ‖trace Z‖ * √((d : ℝ) ^ L) ≤ √((d : ℝ) ^ L) * ‖Z‖ * √((d : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_right h1 hs0.le
    _ = ‖Z‖ * (d : ℝ) ^ L := by rw [mul_comm (√_) ‖Z‖, mul_assoc, hs]

/-- **lem:chf (i)**, first part: `‖e^{iX} - e^{iX'}‖₂ ≤ ‖X - X'‖₂`. -/
theorem n2_expI_sub_le {X X' : Op d L} (hX : Xᴴ = X) (hX' : X'ᴴ = X') :
    n2 (expI X 1 - expI X' 1) ≤ n2 (X - X') := by
  rw [n2_eq, n2_eq]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  simpa using norm_expI_sub_le hX hX' 1

/-- **lem:chf (i)**, second part: `|τ(U e^{iX} V) - τ(U e^{iX'} V)| ≤ ‖X - X'‖₂` for unitary
`U`, `V`. -/
theorem norm_tau_expI_sub_le (hd : 0 < d) {X X' U V : Op d L} (hX : Xᴴ = X) (hX' : X'ᴴ = X')
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    ‖tau (U * expI X 1 * V) - tau (U * expI X' 1 * V)‖ ≤ n2 (X - X') := by
  rw [← tau_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (norm_tau_le hd _).trans ?_
  refine le_trans (le_of_eq ?_) (n2_expI_sub_le hX hX')
  rw [n2_eq, n2_eq, frob_mul_unitary hV, frob_unitary_mul hU]

/-- **lem:chf (ii)**: `|τ(e^{-iθB} τ_t(e^{iθB})) - τ(e^{-iθB'} τ_t(e^{iθB'}))| ≤ 2|θ| ‖B - B'‖₂`,
for the dynamics `τ_t = evo H t` of any Hermitian `H`. -/
theorem norm_tau_twist_sub_le (hd : 0 < d) {H B B' : Op d L} (hH : Hᴴ = H) (hB : Bᴴ = B)
    (hB' : B'ᴴ = B') (θ t : ℝ) :
    ‖tau (expI B (-θ) * evo H t (expI B θ)) - tau (expI B' (-θ) * evo H t (expI B' θ))‖ ≤
      2 * |θ| * n2 (B - B') := by
  have e : tau (expI B (-θ) * evo H t (expI B θ)) - tau (expI B' (-θ) * evo H t (expI B' θ)) =
      tau ((expI B (-θ) - expI B' (-θ)) * evo H t (expI B θ)) +
        tau (expI B' (-θ) * evo H t (expI B θ - expI B' θ)) := by
    rw [Kpz.Singlet.evo_sub, Matrix.sub_mul, Matrix.mul_sub, tau_sub, tau_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hU1 : evo H t (expI B θ) * (evo H t (expI B θ))ᴴ = 1 := by
    rw [Kpz.Singlet.evo_conjTranspose hH, ← Kpz.Singlet.evo_mul, expI_unitary_right hB,
      show evo H t 1 = 1 by simp [evo, Kpz.Singlet.expI_mul_neg]]
  have h1 : ‖tau ((expI B (-θ) - expI B' (-θ)) * evo H t (expI B θ))‖ ≤ |θ| * n2 (B - B') := by
    refine (norm_tau_le hd _).trans ?_
    rw [n2_eq, n2_eq, frob_mul_unitary hU1, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    simpa [abs_neg] using norm_expI_sub_le hB hB' (-θ)
  have h2 : ‖tau (expI B' (-θ) * evo H t (expI B θ - expI B' θ))‖ ≤ |θ| * n2 (B - B') := by
    refine (norm_tau_le hd _).trans ?_
    rw [n2_eq, n2_eq, frob_unitary_mul (expI_unitary_left hB' _), Kpz.Singlet.norm_evo hH,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_expI_sub_le hB hB' θ) (Real.sqrt_nonneg _)
  linarith

/-- **lem:chf (iii)**: `|τ(e^{itH₁} e^{-itH}) - τ(e^{itH₂} e^{-itH})| ≤ |t| ‖H₁ - H₂‖₂`. -/
theorem norm_tau_expI_pair_sub_le (hd : 0 < d) {H H₁ H₂ : Op d L} (hH : Hᴴ = H)
    (h₁ : H₁ᴴ = H₁) (h₂ : H₂ᴴ = H₂) (t : ℝ) :
    ‖tau (expI H₁ t * expI H (-t)) - tau (expI H₂ t * expI H (-t))‖ ≤ |t| * n2 (H₁ - H₂) := by
  rw [← tau_sub, ← Matrix.sub_mul]
  refine (norm_tau_le hd _).trans ?_
  rw [n2_eq, n2_eq, frob_mul_unitary (expI_unitary_right hH _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (norm_expI_sub_le h₁ h₂ t) (Real.sqrt_nonneg _)

/-! ### (iv) Cocycles -/

section Cocycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conjTranspose_I_smul (M : Matrix ι ι ℂ) : (Complex.I • M)ᴴ = -(Complex.I • Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]

theorem hasDerivAt_conjTranspose_cocycle {W B : ℝ → Matrix ι ι ℂ} (hB : ∀ s, (B s)ᴴ = B s)
    (hW : ∀ s, HasDerivAt W (Complex.I • (W s * B s)) s) (s : ℝ) :
    HasDerivAt (fun u => (W u)ᴴ) (-(Complex.I • (B s * (W s)ᴴ))) s := by
  refine ((hW s).star).congr_deriv ?_
  show (Complex.I • (W s * B s))ᴴ = _
  rw [conjTranspose_I_smul, Matrix.conjTranspose_mul, hB]

/-- A solution of `W' = iWA(s)` with Hermitian `A(s)` and `W(0) = 1` is unitary. -/
theorem cocycle_unitary {W A : ℝ → Matrix ι ι ℂ} (hA : ∀ s, (A s)ᴴ = A s)
    (hW : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s) (h0 : W 0 = 1) (s : ℝ) :
    W s * (W s)ᴴ = 1 ∧ (W s)ᴴ * W s = 1 := by
  have hd : ∀ s, HasDerivAt (fun u => W u * (W u)ᴴ) 0 s := by
    intro s
    refine ((hW s).mul (hasDerivAt_conjTranspose_cocycle hA hW s)).congr_deriv ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s 0
  simp only [h0, Matrix.conjTranspose_one, Matrix.one_mul] at hconst
  exact ⟨hconst, mul_eq_one_comm.1 hconst⟩

/-- The derivative of `W(s) W^♭(s)*` for two cocycles. -/
theorem hasDerivAt_cocycle_pair {W W' A B : ℝ → Matrix ι ι ℂ} (hB : ∀ s, (B s)ᴴ = B s)
    (hW : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s)
    (hW' : ∀ s, HasDerivAt W' (Complex.I • (W' s * B s)) s) (s : ℝ) :
    HasDerivAt (fun u => W u * (W' u)ᴴ) (Complex.I • (W s * (A s - B s) * (W' s)ᴴ)) s := by
  refine ((hW s).mul (hasDerivAt_conjTranspose_cocycle hB hW' s)).congr_deriv ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.sub_mul, smul_sub]
  abel

theorem continuous_cocycle_deriv {W W' A B : ℝ → Matrix ι ι ℂ}
    (hW : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s)
    (hW' : ∀ s, HasDerivAt W' (Complex.I • (W' s * B s)) s) (hAc : Continuous A)
    (hBc : Continuous B) :
    Continuous fun s => Complex.I • (W s * (A s - B s) * (W' s)ᴴ) := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun s => (hW s).continuousAt
  have hW'c : Continuous W' := continuous_iff_continuousAt.2 fun s => (hW' s).continuousAt
  exact Continuous.const_smul ((hWc.mul (hAc.sub hBc)).mul hW'c.matrix_conjTranspose) Complex.I

/-- **lem:chf (iv)**, Hilbert--Schmidt norm. -/
theorem norm_sub_le_of_cocycle {W W' A B : ℝ → Matrix ι ι ℂ} (hA : ∀ s, (A s)ᴴ = A s)
    (hB : ∀ s, (B s)ᴴ = B s) (hAc : Continuous A) (hBc : Continuous B)
    (hW : ∀ s, HasDerivAt W (Complex.I • (W s * A s)) s)
    (hW' : ∀ s, HasDerivAt W' (Complex.I • (W' s * B s)) s) (h0 : W 0 = 1) (h0' : W' 0 = 1)
    (t : ℝ) : ‖W t - W' t‖ ≤ |∫ s in (0 : ℝ)..t, ‖A s - B s‖| := by
  have uW := cocycle_unitary hA hW h0
  have uW' := cocycle_unitary hB hW' h0'
  have hb : ∀ s, ‖Complex.I • (W s * (A s - B s) * (W' s)ᴴ)‖ ≤ ‖A s - B s‖ := by
    intro s
    have h1 : (W' s)ᴴ * ((W' s)ᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact (uW' s).2
    rw [Kpz.Singlet.norm_I_smul, frob_mul_unitary h1, frob_unitary_mul (uW s).2]
  have key := norm_sub_le_abs_integral (hasDerivAt_cocycle_pair hB hW hW')
    (continuous_cocycle_deriv hW hW' hAc hBc) (hAc.sub hBc).norm hb t
  simp only [h0, h0', Matrix.conjTranspose_one, Matrix.one_mul] at key
  have e : W t - W' t = (W t * (W' t)ᴴ - 1) * W' t := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, (uW' t).2, Matrix.mul_one, Matrix.one_mul]
  rw [e, frob_mul_unitary (uW' t).1]
  exact key

end Cocycle

end Kpz.TraceState
