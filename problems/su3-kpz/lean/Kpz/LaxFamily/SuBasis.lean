import Mathlib

/-!
# An orthonormal basis of the traceless Hermitian matrices

The settings of `PermLaxFamily` and `WedgeLaxFamily` (`Kpz.LaxFamily.Defs`,
`Kpz.LaxFamily.WedgeDefs`) describe `su(d)` through an orthonormal basis `t^b` of the real vector
space of traceless Hermitian `d × d` matrices for the inner product `(x, y) = 2 Tr(xy)` (the
normalization `Tr(t^a t^b) = ½ δ_ab` of Part I, sec:lax). This file constructs such a basis and
proves the completeness relations that every such basis satisfies.

* `IsSuBasis T`: `T` is such an orthonormal basis.
* `suBasis_isSuBasis`, `exists_isSuBasis`: one exists for every `d`. It is the image of an
  orthonormal basis of the hyperplane `Σ_i v_ii = 0` of `ℝ^{d×d}` (`suK`) under the real-linear map
  `hermOf` onto the Hermitian matrices, which satisfies `Tr(hermOf v · hermOf w) = ⟪v, w⟫/2`.
* `IsSuBasis.complete`: `M = Σ_b 2 Tr(t^b M) t^b` for traceless `M`;
  `IsSuBasis.completeness`: `Σ_b t^b_ij t^b_kl = ½(δ_il δ_jk - δ_ij δ_kl/d)`;
  `IsSuBasis.cas`: `Σ_b [t^b, [t^b, M]] = d M` for traceless `M`.
-/

noncomputable section

open Matrix Finset

namespace Kpz.LaxFamily

/-- `T b` (`b < N`) is an orthonormal basis of the real vector space of traceless Hermitian
`d × d` matrices for the inner product `(x, y) = 2 Tr(xy)`. -/
structure IsSuBasis {N d : ℕ} (T : Fin N → Matrix (Fin d) (Fin d) ℂ) : Prop where
  herm : ∀ b, (T b)ᴴ = T b
  trace_eq_zero : ∀ b, trace (T b) = 0
  trace_mul : ∀ b c, trace (T b * T c) = if b = c then (1 / 2 : ℂ) else 0
  span : ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M → trace M = 0 →
    M ∈ Submodule.span ℝ (Set.range T)

/-! ### Real coordinates of Hermitian matrices -/

section Coord

variable {d : ℕ}

/-- The Hermitian matrix with real coordinates `v ∈ ℝ^{d×d}`: diagonal entries `v_ii/√2`,
entries `(v_ij + i v_ji)/2` above and `(v_ji - i v_ij)/2` below the diagonal. -/
def hermOf (v : EuclideanSpace ℝ (Fin d × Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if i = j then ((v (i, i) / Real.sqrt 2 : ℝ) : ℂ)
    else if i < j then ((v (i, j) : ℂ) + Complex.I * v (j, i)) / 2
    else ((v (j, i) : ℂ) - Complex.I * v (i, j)) / 2

/-- `hermOf` as a real-linear map. -/
def hermL : EuclideanSpace ℝ (Fin d × Fin d) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun := hermOf
  map_add' v w := by
    ext i j
    simp only [hermOf, of_apply, PiLp.add_apply, Matrix.add_apply, Complex.ofReal_add]
    split_ifs <;> push_cast <;> ring
  map_smul' r v := by
    ext i j
    simp only [hermOf, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
      RingHom.id_apply, Complex.real_smul]
    split_ifs <;> push_cast <;> ring

lemma hermL_apply (v : EuclideanSpace ℝ (Fin d × Fin d)) : hermL v = hermOf v := rfl

lemma hermOf_conjTranspose (v : EuclideanSpace ℝ (Fin d × Fin d)) : (hermOf v)ᴴ = hermOf v := by
  ext i j
  simp only [conjTranspose_apply, hermOf, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne', if_neg (not_lt.mpr h.le), if_neg h.ne, if_pos h]
    apply Complex.ext <;> simp
  · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
  · rw [if_neg h.ne', if_pos h, if_neg h.ne, if_neg (not_lt.mpr h.le)]
    apply Complex.ext <;> simp

lemma trace_hermOf (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    trace (hermOf v) = ((∑ i, v (i, i) / Real.sqrt 2 : ℝ) : ℂ) := by
  simp [trace, hermOf]

lemma trace_hermOf_mul (v w : EuclideanSpace ℝ (Fin d × Fin d)) :
    trace (hermOf v * hermOf w) = ((inner ℝ v w / 2 : ℝ) : ℂ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ i j, hermOf v i j * hermOf w j i + hermOf v j i * hermOf w i j
      = (((v (i, j) * w (i, j) + v (j, i) * w (j, i)) / 2 : ℝ) : ℂ) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [hermOf, of_apply, if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le)]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
    · simp only [hermOf, of_apply, if_true]
      have e : v (i, i) / Real.sqrt 2 * (w (i, i) / Real.sqrt 2)
          + v (i, i) / Real.sqrt 2 * (w (i, i) / Real.sqrt 2)
          = (v (i, i) * w (i, i) + v (i, i) * w (i, i)) / 2 := by
        rw [div_mul_div_comm, hs]; ring
      exact_mod_cast e
    · simp only [hermOf, of_apply, if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le)]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
  have h1 : trace (hermOf v * hermOf w) = ∑ i, ∑ j, hermOf v i j * hermOf w j i := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  have h2 : (2 : ℂ) * ∑ i, ∑ j, hermOf v i j * hermOf w j i
      = ∑ i, ∑ j, (hermOf v i j * hermOf w j i + hermOf v j i * hermOf w i j) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => hermOf v j i * hermOf w i j)]
    ring
  have h3 : inner ℝ v w = ∑ i, ∑ j, v (i, j) * w (i, j) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp [mul_comm]
  have h4 : ∑ i, ∑ j, (((v (i, j) * w (i, j) + v (j, i) * w (j, i)) / 2 : ℝ) : ℂ)
      = ((∑ i, ∑ j, v (i, j) * w (i, j) : ℝ) : ℂ) := by
    push_cast
    simp only [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (v (j, i) : ℂ) * w (j, i) / 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [key] at h2
  rw [h4] at h2
  rw [h1, h3, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination h2 / 2

/-- The real coordinates of a matrix, inverse to `hermOf` on the Hermitian matrices. -/
def hermCoord (X : Matrix (Fin d) (Fin d) ℂ) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then Real.sqrt 2 * (X p.1 p.1).re
    else if p.1 < p.2 then 2 * (X p.1 p.2).re else 2 * (X p.2 p.1).im

lemma hermOf_hermCoord (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = X) : hermOf (hermCoord X) = X := by
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hst : ∀ i j, X i j = star (X j i) := fun i j => by rw [← conjTranspose_apply, hX]
  ext i j
  simp only [hermOf, hermCoord, of_apply, PiLp.toLp_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le)]
    apply Complex.ext <;> simp
  · simp only [if_true]
    have him : (X i i).im = 0 := by
      have := congrArg Complex.im (hst i i)
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · simp only [Complex.ofReal_re]; field_simp
    · simp [him]
  · simp only [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le)]
    rw [hst i j]
    apply Complex.ext
    · simp
    · simp; ring

/-- The vector `Σ_i e_ii` of `ℝ^{d×d}`. -/
def diagOne (d : ℕ) : EuclideanSpace ℝ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0

lemma inner_diagOne (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    inner ℝ (diagOne d) v = ∑ i, v (i, i) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [diagOne]
  · intro j _ hj; simp [diagOne, Ne.symm hj]
  · simp

/-- The hyperplane `Σ_i v_ii = 0` of `ℝ^{d×d}`: the coordinates of the traceless Hermitian
matrices. -/
def suK (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) := (ℝ ∙ diagOne d)ᗮ

lemma mem_suK (v : EuclideanSpace ℝ (Fin d × Fin d)) : v ∈ suK d ↔ ∑ i, v (i, i) = 0 := by
  rw [suK, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_diagOne]

end Coord

/-! ### The basis -/

/-- The dimension of `suK d` (it equals `d² - 1`). -/
abbrev suDim (d : ℕ) : ℕ := Module.finrank ℝ (suK d)

/-- An orthonormal basis of `suK d`. -/
def suONB (d : ℕ) : OrthonormalBasis (Fin (suDim d)) ℝ (suK d) := stdOrthonormalBasis ℝ (suK d)

/-- The basis `t^b = hermOf(u_b)` of the traceless Hermitian matrices, for the orthonormal basis
`u_b` of `suK d`. -/
def suBasis (d : ℕ) (b : Fin (suDim d)) : Matrix (Fin d) (Fin d) ℂ :=
  hermOf (suONB d b : EuclideanSpace ℝ (Fin d × Fin d))

theorem suBasis_isSuBasis (d : ℕ) : IsSuBasis (suBasis d) where
  herm b := hermOf_conjTranspose _
  trace_eq_zero b := by
    rw [suBasis, trace_hermOf, ← Finset.sum_div, (mem_suK _).mp (suONB d b).2, zero_div,
      Complex.ofReal_zero]
  trace_mul b c := by
    rw [suBasis, suBasis, trace_hermOf_mul, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp (suONB d).orthonormal b c]
    split_ifs <;> simp
  span M hM htr := by
    have hv : hermCoord M ∈ suK d := by
      rw [mem_suK]
      simp only [hermCoord, PiLp.toLp_apply, if_true]
      rw [← Finset.mul_sum, ← Complex.re_sum]
      have : ∑ i, M i i = trace M := rfl
      rw [this, htr, Complex.zero_re, mul_zero]
    have e := congrArg (fun k : suK d => hermL (k : EuclideanSpace ℝ (Fin d × Fin d)))
      ((suONB d).sum_repr' ⟨hermCoord M, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hermL_apply,
      hermOf_hermCoord M hM] at e
    rw [← e]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- For every `d` there is an orthonormal basis of the traceless Hermitian `d × d` matrices for
`(x, y) = 2 Tr(xy)`. -/
theorem exists_isSuBasis (d : ℕ) :
    ∃ (N : ℕ) (T : Fin N → Matrix (Fin d) (Fin d) ℂ), IsSuBasis T :=
  ⟨_, _, suBasis_isSuBasis d⟩

/-! ### Completeness -/

namespace IsSuBasis

variable {N d : ℕ} {T : Fin N → Matrix (Fin d) (Fin d) ℂ} (hT : IsSuBasis T)
include hT

lemma complete_herm (M : Matrix (Fin d) (Fin d) ℂ) (hM : Mᴴ = M) (htr : trace M = 0) :
    M = ∑ b, (2 * trace (T b * M)) • T b := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hT.span M hM htr)
  have hr' : M = ∑ b, (r b : ℂ) • T b := by
    rw [← hr]; simp_rw [Complex.coe_smul]
  have hcoef : ∀ c, 2 * trace (T c * M) = (r c : ℂ) := by
    intro c
    rw [hr', Finset.mul_sum, trace_sum]
    simp_rw [mul_smul_comm, trace_smul, hT.trace_mul c, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  conv_lhs => rw [hr']
  simp_rw [hcoef]

/-- `M = Σ_b 2 Tr(t^b M) t^b` for traceless `M`. -/
lemma complete (M : Matrix (Fin d) (Fin d) ℂ) (htr : trace M = 0) :
    M = ∑ b, (2 * trace (T b * M)) • T b := by
  set H1 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (M + Mᴴ) with hH1
  set H2 : Matrix (Fin d) (Fin d) ℂ := (-Complex.I / 2) • (M - Mᴴ) with hH2
  have htrs : trace Mᴴ = 0 := by rw [trace_conjTranspose, htr, star_zero]
  have h1 : H1ᴴ = H1 := by
    rw [hH1, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have h2 : H2ᴴ = H2 := by
    rw [hH2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [show (M - Mᴴ) = -(Mᴴ - M) by abel, smul_neg, ← neg_smul]
    congr 1; simp [Complex.conj_I]; ring
  have t1 : trace H1 = 0 := by rw [hH1, trace_smul, trace_add, htr, htrs]; simp
  have t2 : trace H2 = 0 := by rw [hH2, trace_smul, trace_sub, htr, htrs]; simp
  have hM : M = H1 + Complex.I • H2 := by
    rw [hH1, hH2, smul_smul]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      have := Complex.I_mul_I; linear_combination (-1 / 2 : ℂ) * this
    rw [hI, ← smul_add]
    rw [show M + Mᴴ + (M - Mᴴ) = (2 : ℂ) • M by rw [two_smul]; abel, smul_smul]
    norm_num
  have e1 := hT.complete_herm H1 h1 t1
  have e2 := hT.complete_herm H2 h2 t2
  clear_value H1 H2
  subst hM
  conv_lhs => rw [e1, e2]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_smul, ← add_smul]
  congr 1
  rw [mul_add, trace_add, mul_smul_comm, trace_smul, smul_eq_mul]
  ring

/-- `M = Σ_b 2 Tr(t^b M) t^b + (Tr M / d) 1` for every `M`. -/
lemma complete_one (hd : d ≠ 0) (M : Matrix (Fin d) (Fin d) ℂ) :
    M = ∑ b, (2 * trace (T b * M)) • T b + (trace M / d) • 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have htr : trace (M - (trace M / d) • 1) = 0 := by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; ring
  have h := hT.complete _ htr
  have e : ∀ b, trace (T b * (M - (trace M / d) • 1)) = trace (T b * M) := by
    intro b
    rw [mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hT.trace_eq_zero b, smul_zero,
      sub_zero]
  simp_rw [e] at h
  rw [← h]; abel

/-- The completeness relation `Σ_b t^b_ij t^b_kl = ½(δ_il δ_jk - δ_ij δ_kl/d)`. -/
lemma completeness (hd : d ≠ 0) (i j k l : Fin d) :
    ∑ b, T b i j * T b k l
      = (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (if i = j ∧ k = l then 1 else 0) / d) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  set M : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.single l k 1 - ((if l = k then (1 : ℂ) else 0) / d) • 1 with hMdef
  have htrs : trace (Matrix.single l k (1:ℂ)) = if l = k then 1 else 0 := by
    split_ifs with h
    · subst h; simp
    · simp [trace, h]
  have htr : trace M = 0 := by
    rw [hMdef, trace_sub, trace_smul, trace_one, htrs]
    simp only [Fintype.card_fin, smul_eq_mul]
    split_ifs <;> field_simp <;> simp
  have hcoef : ∀ b, trace (T b * M) = T b k l := by
    intro b
    rw [hMdef, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hT.trace_eq_zero b,
      smul_zero, sub_zero]
    simp [trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  have h := congrFun (congrFun (hT.complete M htr) i) j
  simp only [hcoef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [hMdef] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
    smul_eq_mul] at h
  have h' : ∑ b, T b i j * T b k l = (1 / 2 : ℂ) * ∑ x, 2 * T x k l * T x i j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  rw [h', ← h]
  congr 1
  have e1 : (if l = i ∧ k = j then (1:ℂ) else 0) = (if i = l ∧ j = k then 1 else 0) := by
    simp only [eq_comm]
  have e2 : (if l = k then (1:ℂ) else 0) / (d:ℂ) * (if i = j then 1 else 0)
      = (if i = j ∧ k = l then 1 else 0) / d := by
    by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2, eq_comm]
  rw [e1, e2]

/-- `Σ_b t^b M t^b = ½(Tr M - M/d)`. -/
lemma sum_mul_mul (hd : d ≠ 0) (M : Matrix (Fin d) (Fin d) ℂ) :
    ∑ b, T b * M * T b = (1 / 2 : ℂ) • (trace M • 1 - (1 / (d : ℂ)) • M) := by
  ext i l
  have h1 : ∀ b, (T b * M * T b) i l = ∑ j, ∑ k, M j k * (T b i j * T b k l) := by
    intro b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [Matrix.sum_apply]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin N), ← Finset.mul_sum, hT.completeness hd]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, trace,
    diag_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and]
  congr 1
  · by_cases hil : i = l
    · simp only [hil, ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · simp [hil]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp; ring
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hj]
    · simp

/-- The Casimir of the adjoint action: `Σ_b [t^b, [t^b, M]] = d M` for traceless `M`. -/
lemma cas (hd : d ≠ 0) (M : Matrix (Fin d) (Fin d) ℂ) (htr : trace M = 0) :
    ∑ b, (T b * (T b * M - M * T b) - (T b * M - M * T b) * T b) = (d : ℂ) • M := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have e : ∀ b, T b * (T b * M - M * T b) - (T b * M - M * T b) * T b
      = T b * 1 * T b * M - (2 : ℂ) • (T b * M * T b) + M * (T b * 1 * T b) := by
    intro b; simp only [Matrix.mul_one]; rw [two_smul]; noncomm_ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.smul_sum, hT.sum_mul_mul hd, hT.sum_mul_mul hd, trace_one, htr, Fintype.card_fin]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, zero_smul,
    zero_sub, smul_sub, smul_neg, sub_neg_eq_add, smul_smul, sub_mul, mul_sub]
  match_scalars
  field_simp
  ring

end IsSuBasis

end Kpz.LaxFamily
