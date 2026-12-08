import Kpz.Noise.Embed

/-! Generators of a subset of the bonds of the ring and their semigroups (thm:noise-diffusion
(ii), "Locality").

For a set `S` of bonds of the ring, `boxGen J r S` is the sum of the bond terms
`ℓ_j X = i J [P_{j,j+1}, X] + r (P_{j,j+1} X P_{j,j+1} - X)` over `j ∈ S`; for `S` the set of
all bonds it is the generator of eq:noise-gen. Its semigroup `evolS J r S t` is defined, as for
the full generator in `Kpz.Noise.Semigroup`, through the Euclidean coordinates of the
operators. This file proves:

* each bond term is dissipative and has norm at most `b = 2(|J| + |r|)` (in the Euclidean
  norm of the coordinates, a multiple of the Hilbert--Schmidt norm), so `e^{t 𝓛_S}` is a
  contraction for `t ≥ 0`;
* the Duhamel estimate `‖e^{uB} x - e^{uA} x‖ ≤ K u^{m+1}/(m+1)!` whenever `e^{tA}` is a
  contraction and `‖(B - A) e^{sB} x‖ ≤ K s^m/m!` on `[0, u]` (`duhamel_le`);
* the embedding of `Kpz.Noise.Embed` intertwines the semigroup of a set of bonds of a smaller
  system with the semigroup of the image bonds (`emb_evolS`), and a bond outside the range of
  the embedding annihilates every embedded operator (`bondTerm_emb_eq_zero`). -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

/-! ### Exponentials of operators on a Hilbert space -/

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem hasDerivAt_exp_real_apply (A : E →L[ℂ] E) (x : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • A) x)
      (A (NormedSpace.exp ((s : ℂ) • A) x)) s := by
  have h3 := HasDerivAt.scomp s (hasDerivAt_exp_smul_apply (𝕂 := ℂ) A (s : ℂ) x)
    (Complex.ofRealCLM.hasDerivAt (x := s))
  convert h3 using 1
  all_goals first | rfl | simp

/-- **Duhamel's estimate.** If `e^{tA}` is a contraction for `t ≥ 0` and
`‖(B - A) e^{sB} x‖ ≤ K s^m / m!` for `0 ≤ s ≤ u`, then
`‖e^{uB} x - e^{uA} x‖ ≤ K u^{m+1} / (m+1)!`. -/
theorem duhamel_le (A B : E →L[ℂ] E)
    (hA : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖NormedSpace.exp ((t : ℂ) • A) v‖ ≤ ‖v‖)
    (x : E) (K : ℝ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ s ∈ Set.Icc 0 u,
      ‖(B - A) (NormedSpace.exp ((s : ℂ) • B) x)‖ ≤ K * s ^ m / m.factorial) :
    ‖NormedSpace.exp ((u : ℂ) • B) x - NormedSpace.exp ((u : ℂ) • A) x‖
      ≤ K * u ^ (m + 1) / (m + 1).factorial := by
  set g : ℂ → E := fun z =>
    NormedSpace.exp (((u : ℂ) - z) • A) (NormedSpace.exp (z • B) x) with hg
  have hgder : ∀ z : ℂ, HasDerivAt g
      (NormedSpace.exp (((u : ℂ) - z) • A) ((B - A) (NormedSpace.exp (z • B) x))) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (((u : ℂ) - z) • A))
        ((-1 : ℂ) • (NormedSpace.exp (((u : ℂ) - z) • A) * A)) z :=
      (hasDerivAt_exp_smul_const (𝕂 := ℂ) A ((u : ℂ) - z)).scomp z
        ((hasDerivAt_id z).const_sub (u : ℂ))
    have h2 := hasDerivAt_exp_smul_apply (𝕂 := ℂ) B z x
    have h3 := h1.clm_apply h2
    convert h3 using 1
    simp only [sub_apply, map_sub, neg_one_smul,
      neg_apply, mul_apply_eq_comp]
    abel
  set f : ℝ → E := fun s => g (s : ℂ) with hf
  set f' : ℝ → E := fun s =>
    NormedSpace.exp (((u : ℂ) - (s : ℂ)) • A) ((B - A) (NormedSpace.exp ((s : ℂ) • B) x))
  have hder : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    have h3 := HasDerivAt.scomp s (hgder (s : ℂ)) (Complex.ofRealCLM.hasDerivAt (x := s))
    convert h3 using 1
    all_goals first | rfl | simp [f']
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun s => (hder s).continuousAt
  set F : ℝ → E := fun s => f s - f 0
  set Bd : ℝ → ℝ := fun s => K * s ^ (m + 1) / (m + 1).factorial
  have hBd : ∀ s, HasDerivAt Bd (K * s ^ m / m.factorial) s := by
    intro s
    have h1 := ((hasDerivAt_pow (m + 1) s).const_mul K).div_const ((m + 1).factorial : ℝ)
    convert h1 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
    (f := F) (f' := f') (B := Bd) (B' := fun s => K * s ^ m / m.factorial)
    ((hcont.sub continuous_const).continuousOn)
    (fun s _ => ((hder s).sub_const (f 0)).hasDerivWithinAt)
    (by simp [F, Bd])
    hBd
    (fun s hs => by
      have hs' : s ∈ Set.Icc 0 u := Set.Ico_subset_Icc_self hs
      have hus : 0 ≤ u - s := by linarith [hs'.2]
      have := (hA (u - s) hus ((B - A) (NormedSpace.exp ((s : ℂ) • B) x))).trans (h s hs')
      rw [Complex.ofReal_sub] at this
      exact this)
    (Set.right_mem_Icc.2 hu)
  have e1 : f u = NormedSpace.exp ((u : ℂ) • B) x := by
    simp only [f, g, sub_self, exp_zero_smul_apply]
  have e0 : f 0 = NormedSpace.exp ((u : ℂ) • A) x := by
    simp only [f, g, Complex.ofReal_zero, sub_zero, exp_zero_smul_apply]
  simpa only [F, e1, e0] using key

end Exp

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exponential of a dissipative operator is a contraction for `t ≥ 0`. -/
theorem norm_exp_le (A : E →L[ℂ] E) (hA : ∀ v : E, (⟪v, A v⟫_ℂ).re ≤ 0) {t : ℝ} (ht : 0 ≤ t)
    (x : E) : ‖NormedSpace.exp ((t : ℂ) • A) x‖ ≤ ‖x‖ := by
  set y : ℝ → E := fun s => NormedSpace.exp ((s : ℂ) • A) x
  set N : ℝ → ℝ := fun s => (⟪y s, y s⟫_ℂ).re with hN
  have hder : ∀ s, HasDerivAt N ((⟪y s, A (y s)⟫_ℂ + ⟪A (y s), y s⟫_ℂ).re) s := fun s =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_exp_real_apply A x s).inner ℂ (hasDerivAt_exp_real_apply A x s)))
  have hanti : Antitone N := by
    refine antitone_of_deriv_nonpos (fun s => (hder s).differentiableAt) fun s => ?_
    rw [(hder s).deriv, Complex.add_re, ← inner_conj_symm (A (y s)), Complex.conj_re]
    linarith [hA (y s)]
  have h1 := hanti ht
  simp only [hN, y, Complex.ofReal_zero, exp_zero_smul_apply] at h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  norm_cast at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

end Contraction

variable {d N L : ℕ}

/-! ### Bond terms and generators of sets of bonds -/

/-- The term `ℓ_j X = i J [P_{j,j+1}, X] + r (P_{j,j+1} X P_{j,j+1} - X)` of the bond `(j, j+1)`
in eq:noise-gen. -/
def bondTerm (J r : ℝ) (j : Fin L) (X : Op d L) : Op d L :=
  (Complex.I * J) • (bondSwap j * X - X * bondSwap j) +
    (r : ℂ) • (bondSwap j * X * bondSwap j - X)

/-- The generator `𝓛_S = Σ_{j ∈ S} ℓ_j` of the bonds in `S`. -/
def boxGen (J r : ℝ) (S : Finset (Fin L)) (X : Op d L) : Op d L := ∑ j ∈ S, bondTerm J r j X

theorem boxGen_univ (J r : ℝ) (X : Op d L) : boxGen J r univ X = generator J r X := by
  unfold boxGen bondTerm generator
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

theorem bondTerm_add (J r : ℝ) (j : Fin L) (X Y : Op d L) :
    bondTerm J r j (X + Y) = bondTerm J r j X + bondTerm J r j Y := by
  unfold bondTerm
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

theorem bondTerm_smul (J r : ℝ) (j : Fin L) (c : ℂ) (X : Op d L) :
    bondTerm J r j (c • X) = c • bondTerm J r j X := by
  unfold bondTerm
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

theorem bondTerm_sub (J r : ℝ) (j : Fin L) (X Y : Op d L) :
    bondTerm J r j (X - Y) = bondTerm J r j X - bondTerm J r j Y := by
  unfold bondTerm
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  module

/-- The generator of a set of bonds as a linear map. -/
def boxGenLin (J r : ℝ) (S : Finset (Fin L)) : Op d L →ₗ[ℂ] Op d L where
  toFun := boxGen J r S
  map_add' X Y := by
    unfold boxGen
    simp only [bondTerm_add, Finset.sum_add_distrib]
  map_smul' c X := by
    unfold boxGen
    simp only [bondTerm_smul, RingHom.id_apply, Finset.smul_sum]

theorem boxGen_sub (J r : ℝ) (S : Finset (Fin L)) (X Y : Op d L) :
    boxGen J r S (X - Y) = boxGen J r S X - boxGen J r S Y :=
  (boxGenLin J r S).map_sub X Y

/-- For `S ⊆ T`, `𝓛_T - 𝓛_S` is the sum of the bond terms of `T ∖ S`. -/
theorem boxGen_sub_boxGen (J r : ℝ) {S T : Finset (Fin L)} (h : S ⊆ T) (X : Op d L) :
    boxGen J r T X - boxGen J r S X = ∑ j ∈ T \ S, bondTerm J r j X := by
  unfold boxGen
  rw [← Finset.sum_sdiff h, add_sub_cancel_right]

/-! ### The semigroup of a set of bonds -/

/-- The generator of a set of bonds in coordinates. -/
def genS (J r : ℝ) (S : Finset (Fin L)) : Crd d L →L[ℂ] Crd d L :=
  LinearMap.toContinuousLinearMap
    (opEquiv.toLinearMap ∘ₗ boxGenLin J r S ∘ₗ opEquiv.symm.toLinearMap)

theorem genS_apply (J r : ℝ) (S : Finset (Fin L)) (X : Op d L) :
    genS J r S (opEquiv X) = opEquiv (boxGen J r S X) := by
  simp [genS, boxGenLin]

theorem genS_pow_apply (J r : ℝ) (S : Finset (Fin L)) (n : ℕ) (X : Op d L) :
    (genS J r S ^ n) (opEquiv X) = opEquiv ((boxGen J r S)^[n] X) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, genS_apply, ih, Function.iterate_succ_apply]

/-- The semigroup `e^{t 𝓛_S}` of a set of bonds, acting on operators. -/
def evolS (J r : ℝ) (S : Finset (Fin L)) (t : ℝ) (X : Op d L) : Op d L :=
  opEquiv.symm (NormedSpace.exp ((t : ℂ) • genS J r S) (opEquiv X))

theorem opEquiv_evolS (J r : ℝ) (S : Finset (Fin L)) (t : ℝ) (X : Op d L) :
    opEquiv (evolS J r S t X) = NormedSpace.exp ((t : ℂ) • genS J r S) (opEquiv X) := by
  rw [evolS, LinearEquiv.apply_symm_apply]

theorem evolS_sub (J r : ℝ) (S : Finset (Fin L)) (t : ℝ) (X Y : Op d L) :
    evolS J r S t (X - Y) = evolS J r S t X - evolS J r S t Y := by
  unfold evolS
  rw [map_sub, map_sub, map_sub]

theorem evolS_hasSum (J r : ℝ) (S : Finset (Fin L)) (t : ℝ) (X : Op d L) :
    HasSum (fun n : ℕ => ((t ^ n / n.factorial : ℝ) : ℂ) • (boxGen J r S)^[n] X)
      (evolS J r S t X) := by
  have h := (exp_smul_hasSum (genS J r S) (t : ℂ) (opEquiv X)).mapL
    (LinearMap.toContinuousLinearMap (opEquiv (d := d) (L := L)).symm.toLinearMap)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_smul,
    genS_pow_apply, LinearEquiv.symm_apply_apply] at h
  have e : evolS J r S t X = opEquiv.symm (NormedSpace.exp ((t : ℂ) • genS J r S) (opEquiv X)) :=
    rfl
  rw [e]
  convert h using 2 with n
  push_cast
  ring_nf

theorem genS_univ (J r : ℝ) : (genS J r univ : Crd d L →L[ℂ] Crd d L) = genE J r := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨X, rfl⟩ := opEquiv.surjective v
  rw [genS_apply, genE_apply, boxGen_univ]

theorem evolS_univ (J r t : ℝ) (X : Op d L) : evolS J r univ t X = evolution J r t X := by
  rw [evolution_eq, evolS, genS_univ]
  rfl

/-! ### Dissipativity and the norm of a bond term -/

open HilbertSchmidt

theorem inner_opEquiv (X Y : Op d L) :
    ⟪opEquiv X, opEquiv Y⟫_ℂ = (d : ℂ) ^ L * ip X Y := by
  rw [ip_eq_inner]
  by_cases h : (d : ℂ) ^ L = 0
  · have hd : d = 0 ∧ L ≠ 0 := by
      have := pow_eq_zero_iff'.1 h
      exact ⟨by exact_mod_cast this.1, this.2⟩
    have : IsEmpty (Config d L) := by
      obtain ⟨hd0, hL⟩ := hd
      subst hd0
      exact ⟨fun w => (w ⟨0, Nat.pos_of_ne_zero hL⟩).elim0⟩
    rw [h, zero_mul, PiLp.inner_apply, Finset.univ_eq_empty, Finset.sum_empty]
  · field_simp

theorem norm_opEquiv_sq (X : Op d L) : ‖opEquiv X‖ ^ 2 = (d : ℝ) ^ L * ‖X‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_opEquiv, norm_sq_eq_ip]
  have : ((d : ℂ) ^ L) = (((d : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
  rw [this, RCLike.re_to_complex, Complex.re_ofReal_mul]

theorem norm_opEquiv (X : Op d L) : ‖opEquiv X‖ = √((d : ℝ) ^ L) * ‖X‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (opEquiv X)), norm_opEquiv_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg X)]

theorem ip_mul_bondSwap (j : Fin L) (X Y : Op d L) :
    ip (X * bondSwap j) Y = ip X (Y * bondSwap j) := by
  unfold ip
  rw [conjTranspose_mul, bondSwap_conjTranspose, Matrix.mul_assoc, ntrace_mul_comm,
    Matrix.mul_assoc]

theorem norm_bondSwap_mul (j : Fin L) (X : Op d L) : ‖bondSwap j * X‖ = ‖X‖ := by
  have h : ‖bondSwap j * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [norm_sq_eq_ip, norm_sq_eq_ip, ip_bondSwap_mul, bondSwap_mul_cancel]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_mul_bondSwap (j : Fin L) (X : Op d L) : ‖X * bondSwap j‖ = ‖X‖ := by
  have h : ‖X * bondSwap j‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [norm_sq_eq_ip, norm_sq_eq_ip, ip_mul_bondSwap, mul_bondSwap_cancel]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_bondTerm_le (J r : ℝ) (j : Fin L) (X : Op d L) :
    ‖bondTerm J r j X‖ ≤ 2 * (|J| + |r|) * ‖X‖ := by
  unfold bondTerm
  have h1 : ‖bondSwap j * X - X * bondSwap j‖ ≤ 2 * ‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_bondSwap_mul, norm_mul_bondSwap]
    linarith
  have h2 : ‖bondSwap j * X * bondSwap j - X‖ ≤ 2 * ‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul_bondSwap, norm_bondSwap_mul]
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg J)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
  nlinarith [norm_nonneg X]

/-- `‖ℓ_j X‖ ≤ 2(|J| + |r|) ‖X‖` in the Euclidean norm of the coordinates. -/
theorem norm_opEquiv_bondTerm_le (J r : ℝ) (j : Fin L) (X : Op d L) :
    ‖opEquiv (bondTerm J r j X)‖ ≤ 2 * (|J| + |r|) * ‖opEquiv X‖ := by
  rw [norm_opEquiv, norm_opEquiv]
  have := mul_le_mul_of_nonneg_left (norm_bondTerm_le J r j X) (Real.sqrt_nonneg ((d : ℝ) ^ L))
  linarith

theorem norm_opEquiv_sum_bondTerm_le (J r : ℝ) (D : Finset (Fin L)) (X : Op d L) :
    ‖opEquiv (∑ j ∈ D, bondTerm J r j X)‖ ≤ D.card * (2 * (|J| + |r|)) * ‖opEquiv X‖ := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ D, ‖opEquiv (bondTerm J r j X)‖ ≤ ∑ _j ∈ D, 2 * (|J| + |r|) * ‖opEquiv X‖ :=
        Finset.sum_le_sum fun j _ => norm_opEquiv_bondTerm_le J r j X
    _ = D.card * (2 * (|J| + |r|)) * ‖opEquiv X‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem conj_ip (X Y : Op d L) : conj (ip X Y) = ip Y X := ip_conj_symm Y X

theorem im_ip_mul_bondSwap (j : Fin L) (X : Op d L) : (ip X (X * bondSwap j)).im = 0 := by
  have h : conj (ip X (X * bondSwap j)) = ip X (X * bondSwap j) := by
    rw [conj_ip, ip_mul_bondSwap]
  exact Complex.conj_eq_iff_im.1 h

theorem im_ip_bondSwap_conj (j : Fin L) (X : Op d L) :
    (ip X (bondSwap j * X * bondSwap j)).im = 0 := by
  have h : conj (ip X (bondSwap j * X * bondSwap j)) = ip X (bondSwap j * X * bondSwap j) := by
    rw [conj_ip, ip_bondSwap_conj]
  exact Complex.conj_eq_iff_im.1 h

theorem im_ip_bondSwap_mul' (j : Fin L) (X : Op d L) : (ip X (bondSwap j * X)).im = 0 := by
  have h : conj (ip X (bondSwap j * X)) = ip X (bondSwap j * X) := by
    rw [conj_ip, ip_bondSwap_mul]
  exact Complex.conj_eq_iff_im.1 h

theorem re_ip_bondTerm_nonpos (J r : ℝ) (hr : 0 ≤ r) (j : Fin L) (X : Op d L) :
    (ip X (bondTerm J r j X)).re ≤ 0 := by
  have hc : (ip X (bondSwap j * X * bondSwap j)).re ≤ (ip X X).re := by
    have h1 := re_inner_le_norm (𝕜 := ℂ) X (bondSwap j * X * bondSwap j)
    rw [norm_mul_bondSwap, norm_bondSwap_mul, inner_eq_ip, RCLike.re_to_complex] at h1
    rw [← norm_sq_eq_ip]
    nlinarith
  unfold bondTerm
  rw [← inner_eq_ip, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right,
    inner_sub_right]
  simp only [inner_eq_ip]
  have ha := im_ip_bondSwap_mul' j X
  have hb := im_ip_mul_bondSwap j X
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, ha, hb, zero_mul, sub_zero, mul_zero,
    one_mul, Complex.mul_im]
  nlinarith

theorem re_inner_genS_nonpos (J r : ℝ) (hr : 0 ≤ r) (S : Finset (Fin L)) (v : Crd d L) :
    (⟪v, genS J r S v⟫_ℂ).re ≤ 0 := by
  obtain ⟨X, rfl⟩ := opEquiv.surjective v
  rw [genS_apply, inner_opEquiv]
  have hsum : ip X (boxGen J r S X) = ∑ j ∈ S, ip X (bondTerm J r j X) := by
    unfold boxGen
    rw [← inner_eq_ip, inner_sum]
    rfl
  have h : (ip X (boxGen J r S X)).re ≤ 0 := by
    rw [hsum, Complex.re_sum]
    exact Finset.sum_nonpos fun j _ => re_ip_bondTerm_nonpos J r hr j X
  have : ((d : ℂ) ^ L) = (((d : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- `e^{t 𝓛_S}` is a contraction for `t ≥ 0`. -/
theorem norm_exp_genS_le (J r : ℝ) (hr : 0 ≤ r) (S : Finset (Fin L)) {t : ℝ} (ht : 0 ≤ t)
    (v : Crd d L) : ‖NormedSpace.exp ((t : ℂ) • genS J r S) v‖ ≤ ‖v‖ :=
  norm_exp_le _ (re_inner_genS_nonpos J r hr S) ht v

/-! ### Embedded systems -/

theorem emb_bondTerm {e : Fin N → Fin L} (he : Function.Injective e) (J r : ℝ) {j : Fin N}
    (hj : e (next j) = next (e j)) (Y : Op d N) :
    emb e (bondTerm J r j Y) = bondTerm J r (e j) (emb e Y) := by
  unfold bondTerm bondSwap
  rw [emb_add, emb_smul, emb_smul, emb_sub, emb_sub, emb_mul he, emb_mul he, emb_mul he,
    emb_mul he, emb_swapOp he, hj]

theorem emb_boxGen {e : Fin N → Fin L} (he : Function.Injective e) (J r : ℝ) {S : Finset (Fin N)}
    (hS : ∀ j ∈ S, e (next j) = next (e j)) (Y : Op d N) :
    emb e (boxGen J r S Y) = boxGen J r (S.image e) (emb e Y) := by
  unfold boxGen
  rw [emb_sum, Finset.sum_image fun a _ b _ h => he h]
  exact Finset.sum_congr rfl fun j hj => emb_bondTerm he J r (hS j hj) Y

theorem emb_boxGen_iterate {e : Fin N → Fin L} (he : Function.Injective e) (J r : ℝ)
    {S : Finset (Fin N)} (hS : ∀ j ∈ S, e (next j) = next (e j)) (n : ℕ) (Y : Op d N) :
    emb e ((boxGen J r S)^[n] Y) = (boxGen J r (S.image e))^[n] (emb e Y) := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, emb_boxGen he J r hS]

/-- The embedding intertwines the semigroups: `emb (e^{t 𝓛_S} Y) = e^{t 𝓛_{e(S)}} emb Y`. -/
theorem emb_evolS {e : Fin N → Fin L} (he : Function.Injective e) (J r : ℝ) {S : Finset (Fin N)}
    (hS : ∀ j ∈ S, e (next j) = next (e j)) (t : ℝ) (Y : Op d N) :
    emb e (evolS J r S t Y) = evolS J r (S.image e) t (emb e Y) := by
  have h := (evolS_hasSum J r S t Y).map (embLin (d := d) e) (continuous_emb e)
  refine h.unique ?_
  convert evolS_hasSum J r (S.image e) t (emb e Y) using 1
  funext n
  change emb e _ = _
  rw [emb_smul, emb_boxGen_iterate he J r hS]

/-- A bond with both sites outside the range of `e` annihilates every embedded operator. -/
theorem bondTerm_emb_eq_zero {e : Fin N → Fin L} (J r : ℝ) {j : Fin L} (hj : ∀ i, e i ≠ j)
    (hj' : ∀ i, e i ≠ next j) (Y : Op d N) : bondTerm J r j (emb e Y) = 0 := by
  have h := swapOp_mul_emb (d := d) hj hj' Y
  unfold bondTerm bondSwap
  rw [h, sub_self, Matrix.mul_assoc, swapOp_mul_self, Matrix.mul_one, sub_self, smul_zero,
    smul_zero, add_zero]

end Kpz.Noise
