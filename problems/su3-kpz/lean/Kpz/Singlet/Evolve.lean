import Kpz.Singlet.Chain

/-! Heisenberg evolution of finite matrices and the two-measurement law (sec:singlet, before lem:colour-chain).

For a matrix `H`, `evo H t A = e^{itH} A e^{-itH}`. This file collects its algebraic properties,
its derivative in `t`, invariance of the trace and of the Hilbert--Schmidt (Frobenius) norm for
Hermitian `H`, and the identity `‖τ_t(g) - g‖² = Σ_{w,w'} |⟨w|e^{itH}|w'⟩|² (g(w') - g(w))²` for
a real diagonal operator `g` (eq:singlet-twomeas). -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary `e^{itH}`. -/
def expI (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ := NormedSpace.exp (t • (Complex.I • H))

/-- Heisenberg evolution `e^{itH} A e^{-itH}`. -/
def evo (H : Matrix ι ι ℂ) (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  expI H t * A * expI H (-t)

theorem evolve_eq_evo {d L : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (A : Op d L) :
    evolve J t A = evo (hamiltonian J L) t A := rfl

variable (H : Matrix ι ι ℂ)

@[simp] theorem expI_zero : expI H 0 = 1 := by simp [expI]

theorem expI_add (s t : ℝ) : expI H (s + t) = expI H s * expI H t := by
  unfold expI
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

theorem expI_mul_neg (t : ℝ) : expI H t * expI H (-t) = 1 := by
  rw [← expI_add, add_neg_cancel, expI_zero]

theorem expI_neg_mul (t : ℝ) : expI H (-t) * expI H t = 1 := by
  rw [← expI_add, neg_add_cancel, expI_zero]

theorem expI_neg_matrix (t : ℝ) : expI (-H) t = expI H (-t) := by
  unfold expI; congr 1; simp

variable {H}

theorem expI_conjTranspose (hH : Hᴴ = H) (t : ℝ) : (expI H t)ᴴ = expI H (-t) := by
  unfold expI
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hH]
  congr 1
  simp [neg_smul]

theorem commute_expI {A : Matrix ι ι ℂ} (h : Commute H A) (t : ℝ) : Commute (expI H t) A :=
  ((h.smul_left Complex.I).smul_left t).exp_left

theorem evo_of_commute {A : Matrix ι ι ℂ} (h : Commute H A) (t : ℝ) : evo H t A = A := by
  unfold evo
  rw [(commute_expI h t).eq, Matrix.mul_assoc, expI_mul_neg, Matrix.mul_one]

variable (H)

@[simp] theorem evo_zero_time (A : Matrix ι ι ℂ) : evo H 0 A = A := by simp [evo]

@[simp] theorem evo_zero_matrix (t : ℝ) (A : Matrix ι ι ℂ) : evo 0 t A = A :=
  evo_of_commute (Commute.zero_left A) t

@[simp] theorem evo_zero_arg (t : ℝ) : evo H t 0 = 0 := by simp [evo]

theorem evo_mul (t : ℝ) (A B : Matrix ι ι ℂ) : evo H t (A * B) = evo H t A * evo H t B := by
  unfold evo
  calc expI H t * (A * B) * expI H (-t)
      = expI H t * A * 1 * B * expI H (-t) := by simp [Matrix.mul_assoc]
    _ = expI H t * A * (expI H (-t) * expI H t) * B * expI H (-t) := by rw [expI_neg_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem evo_add (t : ℝ) (A B : Matrix ι ι ℂ) : evo H t (A + B) = evo H t A + evo H t B := by
  simp [evo, Matrix.mul_add, Matrix.add_mul]

theorem evo_sub (t : ℝ) (A B : Matrix ι ι ℂ) : evo H t (A - B) = evo H t A - evo H t B := by
  simp [evo, Matrix.mul_sub, Matrix.sub_mul]

theorem evo_neg (t : ℝ) (A : Matrix ι ι ℂ) : evo H t (-A) = -evo H t A := by
  simp [evo]

theorem evo_smul (t : ℝ) (c : ℂ) (A : Matrix ι ι ℂ) : evo H t (c • A) = c • evo H t A := by
  simp [evo]

theorem evo_self (t : ℝ) : evo H t H = H := evo_of_commute (Commute.refl H) t

/-- The generator of the evolution in both forms. -/
theorem evo_commutator (t : ℝ) (A : Matrix ι ι ℂ) :
    evo H t (Complex.I • (H * A - A * H)) =
      Complex.I • (H * evo H t A - evo H t A * H) := by
  rw [evo_smul, evo_sub, evo_mul, evo_mul, evo_self]

theorem evo_evo (s t : ℝ) (A : Matrix ι ι ℂ) : evo H s (evo H t A) = evo H (s + t) A := by
  unfold evo
  rw [expI_add, show -(s + t) = -t + -s by ring, expI_add]
  simp only [Matrix.mul_assoc]

theorem evo_neg_matrix (t : ℝ) (A : Matrix ι ι ℂ) : evo (-H) t A = evo H (-t) A := by
  unfold evo; rw [expI_neg_matrix, expI_neg_matrix]

variable {H}

/-- A summand of the Hamiltonian that commutes with the rest and with the observable does not
contribute to the evolution. -/
theorem evo_add_of_commute {K A : Matrix ι ι ℂ} (hKH : Commute K H) (hKA : Commute K A) (t : ℝ) :
    evo (H + K) t A = evo H t A := by
  have hsplit : ∀ s : ℝ, expI (H + K) s = expI H s * expI K s := by
    intro s
    unfold expI
    rw [smul_add, smul_add]
    exact Matrix.exp_add_of_commute _ _ (((hKH.symm.smul_left Complex.I).smul_right Complex.I).smul_left
      s |>.smul_right s)
  have hcomm : Commute (expI K (-t)) (expI H (-t)) := by
    unfold expI
    exact (((hKH.smul_left Complex.I).smul_right Complex.I).smul_left (-t) |>.smul_right
      (-t)).exp_left.exp_right
  have hK := evo_of_commute hKA t
  unfold evo at hK ⊢
  rw [hsplit, hsplit, ← hcomm.eq]
  calc expI H t * expI K t * A * (expI K (-t) * expI H (-t))
      = expI H t * (expI K t * A * expI K (-t)) * expI H (-t) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hK]

theorem evo_conjTranspose (hH : Hᴴ = H) (t : ℝ) (A : Matrix ι ι ℂ) :
    (evo H t A)ᴴ = evo H t Aᴴ := by
  unfold evo
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, expI_conjTranspose hH,
    expI_conjTranspose hH, neg_neg, Matrix.mul_assoc]

variable (H)

theorem trace_evo (t : ℝ) (A : Matrix ι ι ℂ) : trace (evo H t A) = trace A := by
  unfold evo
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, expI_neg_mul, Matrix.one_mul]

theorem hasDerivAt_expI (t : ℝ) : HasDerivAt (expI H) (expI H t * (Complex.I • H)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H) t

theorem hasDerivAt_expI_neg (t : ℝ) :
    HasDerivAt (fun s => expI H (-s)) (-((Complex.I • H) * expI H (-t))) t := by
  have h : HasDerivAt (expI H) ((Complex.I • H) * expI H (-t)) (-t) :=
    hasDerivAt_exp_smul_const' (Complex.I • H) (-t)
  change HasDerivAt (expI H ∘ Neg.neg) _ t
  apply (h.scomp t (hasDerivAt_neg' t)).congr_deriv
  exact neg_one_smul ℝ _

/-- Derivative of the evolution of a time-dependent matrix. -/
theorem hasDerivAt_evo_comp {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => evo H s (Y s))
      (evo H t (Complex.I • (H * Y t - Y t * H)) + evo H t Y') t := by
  change HasDerivAt (fun s => expI H s * Y s * expI H (-s))
    (expI H t * (Complex.I • (H * Y t - Y t * H)) * expI H (-t) + expI H t * Y' * expI H (-t)) t
  have h1 := (hasDerivAt_expI H t).mul hY
  have h2 := h1.mul (hasDerivAt_expI_neg H t)
  refine h2.congr_deriv ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_sub, Pi.mul_apply]
  abel

theorem hasDerivAt_evo (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s => evo H s A) (evo H t (Complex.I • (H * A - A * H))) t := by
  have h := hasDerivAt_evo_comp H (hasDerivAt_const t A)
  exact h.congr_deriv (by rw [evo_zero_arg, add_zero])

/-! ### The Hilbert--Schmidt norm -/

/-- The squared Hilbert--Schmidt norm `tr(A* A)`. -/
def hs (A : Matrix ι ι ℂ) : ℝ := (trace (Aᴴ * A)).re

omit [DecidableEq ι] in
theorem hs_eq_sum (A : Matrix ι ι ℂ) : hs A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold hs
  rw [Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

theorem frobenius_sq (A : Matrix ι ι ℂ) : ‖A‖ ^ 2 = hs A := by
  rw [hs_eq_sum, Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem hs_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hs A := by
  rw [← frobenius_sq]; positivity

theorem frobenius_eq_sqrt (A : Matrix ι ι ℂ) : ‖A‖ = √(hs A) := by
  rw [← frobenius_sq, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
theorem hs_of_hermitian {A : Matrix ι ι ℂ} (hA : Aᴴ = A) : hs A = (trace (A * A)).re := by
  unfold hs; rw [hA]

variable {H}

theorem hs_evo (hH : Hᴴ = H) (t : ℝ) (A : Matrix ι ι ℂ) : hs (evo H t A) = hs A := by
  unfold hs
  rw [evo_conjTranspose hH, ← evo_mul, trace_evo]

/-- The evolution under a Hermitian matrix is an isometry for the Hilbert--Schmidt norm. -/
theorem norm_evo (hH : Hᴴ = H) (t : ℝ) (A : Matrix ι ι ℂ) : ‖evo H t A‖ = ‖A‖ := by
  rw [frobenius_eq_sqrt, frobenius_eq_sqrt, hs_evo hH]

theorem norm_I_smul (A : Matrix ι ι ℂ) : ‖Complex.I • A‖ = ‖A‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

/-- The real inner product `Re tr(A* B)` is bounded by the product of the norms. -/
theorem abs_re_trace_le (A B : Matrix ι ι ℂ) : |(trace (Aᴴ * B)).re| ≤ ‖A‖ * ‖B‖ := by
  have key : ∀ x : ℝ, 0 ≤ hs A * (x * x) + 2 * (trace (Aᴴ * B)).re * x + hs B := by
    intro x
    have h := hs_nonneg ((x : ℂ) • A + B)
    have e : hs ((x : ℂ) • A + B) = hs A * (x * x) + 2 * (trace (Aᴴ * B)).re * x + hs B := by
      unfold hs
      have h1 : trace (Bᴴ * A) = star (trace (Aᴴ * B)) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        h1, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
      ring
    rwa [e] at h
  have hdisc := discrim_le_zero key
  rw [discrim] at hdisc
  have h1 : (trace (Aᴴ * B)).re ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, frobenius_sq, frobenius_sq]; nlinarith
  exact abs_le_of_sq_le_sq' h1 (by positivity) |> abs_le.2

/-! ### The two-measurement law -/

variable (H)

/-- The transition weight `|⟨w|e^{itH}|w'⟩|²` of the two-measurement law (sec:singlet, before lem:colour-chain). -/
def tw (t : ℝ) (w w' : ι) : ℝ := ‖expI H t w w'‖ ^ 2

theorem tw_nonneg (t : ℝ) (w w' : ι) : 0 ≤ tw H t w w' := by unfold tw; positivity

variable {H}

theorem sum_tw_right (hH : Hᴴ = H) (t : ℝ) (w : ι) : ∑ w', tw H t w w' = 1 := by
  have h := congrFun (congrFun (expI_mul_neg H t) w) w
  rw [← expI_conjTranspose hH, Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [tw, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem sum_tw_left (hH : Hᴴ = H) (t : ℝ) (w' : ι) : ∑ w, tw H t w w' = 1 := by
  have h := congrFun (congrFun (expI_neg_mul H t) w') w'
  rw [← expI_conjTranspose hH, Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.one_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tw, Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The diagonal of an evolved diagonal operator is its average over the transition weights. -/
theorem evo_diagonal_apply_self (hH : Hᴴ = H) (t : ℝ) (g : ι → ℂ) (w : ι) :
    evo H t (diagonal g) w w = ∑ w', (tw H t w w' : ℂ) * g w' := by
  unfold evo
  rw [← expI_conjTranspose hH, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, tw,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- eq:singlet-twomeas: for a real diagonal operator `g`,
`‖τ_t(g) - g‖² = Σ_{w,w'} |⟨w|e^{itH}|w'⟩|² (g(w') - g(w))²`. -/
theorem hs_evo_diagonal_sub (hH : Hᴴ = H) (t : ℝ) (g : ι → ℝ) :
    hs (evo H t (diagonal fun w => (g w : ℂ)) - diagonal fun w => (g w : ℂ)) =
      ∑ w, ∑ w', tw H t w w' * (g w' - g w) ^ 2 := by
  set G : Matrix ι ι ℂ := diagonal fun w => (g w : ℂ) with hG
  have hGh : Gᴴ = G := by
    rw [hG, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun w => Complex.conj_ofReal (g w))
  have hEh : (evo H t G)ᴴ = evo H t G := by rw [evo_conjTranspose hH, hGh]
  have hdiag : hs G = ∑ w, g w ^ 2 := by
    rw [hs_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single w]
    · rw [hG, Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro w' _ h; rw [hG, Matrix.diagonal_apply_ne _ h.symm]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcross : (trace (G * evo H t G)).re = ∑ w, ∑ w', tw H t w w' * (g w * g w') := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.diag_apply, hG, Matrix.diagonal_mul, evo_diagonal_apply_self hH, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hexp : hs (evo H t G - G) = hs (evo H t G) - 2 * (trace (G * evo H t G)).re + hs G := by
    unfold hs
    rw [Matrix.conjTranspose_sub, hEh, hGh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [Matrix.trace_mul_comm (evo H t G) G]
    ring
  rw [hexp, hs_evo hH, hdiag, hcross]
  have h1 : ∑ w, ∑ w', tw H t w w' * (g w' - g w) ^ 2 =
      ∑ w, ∑ w', tw H t w w' * g w' ^ 2 - 2 * ∑ w, ∑ w', tw H t w w' * (g w * g w') +
        ∑ w, ∑ w', tw H t w w' * g w ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w' _ => ?_
    ring
  have h2 : ∑ w, ∑ w', tw H t w w' * g w' ^ 2 = ∑ w, g w ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Finset.sum_mul, sum_tw_left hH, one_mul]
  have h3 : ∑ w, ∑ w', tw H t w w' * g w ^ 2 = ∑ w, g w ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, sum_tw_right hH, one_mul]
  rw [h1, h2, h3]

/-- A permutation of the basis that preserves the matrix elements of `H` preserves those of
`e^{itH}`, hence the transition weights. -/
theorem expI_submatrix (σ : Equiv.Perm ι) (h : H.submatrix σ σ = H) (t : ℝ) :
    (expI H t).submatrix σ σ = expI H t := by
  unfold expI
  have h1 := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ σ.symm) (by
    change Continuous fun M : Matrix ι ι ℂ => M.submatrix σ σ
    exact continuous_id.matrix_submatrix σ σ) (t • (Complex.I • H))
  have h2 : (NormedSpace.exp (t • (Complex.I • H))).submatrix σ σ =
      NormedSpace.exp ((t • (Complex.I • H)).submatrix σ σ) := h1
  rw [h2]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply]
  rw [← Matrix.submatrix_apply H σ σ, h]

theorem tw_perm (σ : Equiv.Perm ι) (h : H.submatrix σ σ = H) (t : ℝ) (w w' : ι) :
    tw H t (σ w) (σ w') = tw H t w w' := by
  unfold tw
  rw [← Matrix.submatrix_apply (expI H t) σ σ, expI_submatrix σ h]

end Kpz.Singlet
