import Kpz.Singlet.Anchored
import Kpz.Fibre.L2
import Kpz.Fibre.Measures

/-!
# The fibre dynamics as a function of the wavevector

For a Hermitian nearest-neighbour bond, the fibre `U_t(k) = Uf t k` of the dynamics depends on
`k` through `e^{ik}`, and continuously:

* `Uf_periodic`: `U_t(k + 2π) = U_t(k)`;
* `continuous_inner_Uf`, `continuous_Uf_k`: `k ↦ U_t(k) b` is continuous (weakly from the
  matrix elements of local vectors, lem:measures-everywhere, then strongly because `U_t(k)` is
  unitary);
* `UfC t b`: the continuous function `k ↦ U_t(k) b` on the circle `𝕋`;
* `fibL2_Kf`: the fibre function of `b ∈ 𝒦_f` is the constant `b`;
* `fibL2_U_Kf`: **the fibre function of `U_t b` is `k ↦ U_t(k) b`** for every `b ∈ 𝒦_f`, as an
  element of `L²(𝕋, dk/2π; 𝒦_f)` (`Kpz.Fibre.fibL2`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d] (η : Bond d)

lemma zk_add_two_pi (k r : ℝ) : zk (k + 2 * Real.pi) r = zk k r := by
  unfold zk
  congr 1
  rw [show -((k + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      -(k : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma Jz_add_two_pi (k r : ℝ) : (Jz (k + 2 * Real.pi) r : Hs d →L[ℂ] Hs d) = Jz k r := by
  unfold Jz; rw [zk_add_two_pi]

lemma fibOp_add_two_pi (M : Hs d →L[ℂ] Hs d) (k : ℝ) :
    fibOp M (k + 2 * Real.pi) = fibOp M k := by
  refine ContinuousLinearMap.ext fun b => ?_
  refine ext_inner_left ℂ fun a => ?_
  have e : wf M (k + 2 * Real.pi) (a : Hs d) (b : Hs d) = wf M k a b :=
    funext fun r => by unfold wf; rw [Jz_add_two_pi]
  rw [inner_fibOp, inner_fibOp, e]

/-- `U_t(k)` is `2π`-periodic in `k`. -/
lemma Uf_periodic (t : ℝ) (b : Kf d) :
    Function.Periodic (fun k => η.Uf t k b) (2 * Real.pi) := by
  intro k
  simp only [Bond.Uf, fibOp_add_two_pi]

/-- **Weak continuity in `k`.** -/
lemma continuous_inner_Uf (t : ℝ) (a b : Kf d) : Continuous fun k => ⟪a, η.Uf t k b⟫_ℂ := by
  have hloc : ∀ a b : Kf d, (a : Hs d) ∈ Loc d → (b : Hs d) ∈ Loc d →
      Continuous fun k => ⟪a, η.Uf t k b⟫_ℂ := by
    intro a b ha hb
    have hA : (a : Hs d) ∈ L0 d := Submodule.mem_inf.2 ⟨ha, Kf_le_H0 a.2⟩
    have e : (fun k => ⟪a, η.Uf t k b⟫_ℂ) = fun k => η.phi a b k t := funext fun k =>
      η.inner_Uf hA hb (hasFib_self k a.2) (hasFib_self k b.2) t
    rw [e]
    exact η.continuous_phi_k hA hb t
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε', hε', hu'⟩ := Metric.mem_uniformity_dist.1 hu
  set ε := ε' / 2 with hεdef
  have hε : 0 < ε := by positivity
  suffices h : ∃ F : ℝ → ℂ, Continuous F ∧ ∀ k, dist (⟪a, η.Uf t k b⟫_ℂ) (F k) ≤ ε by
    obtain ⟨F, hF, hFk⟩ := h
    exact ⟨F, hF, fun k => hu' ((hFk k).trans_lt (by rw [hεdef]; linarith))⟩
  set δ := ε / (‖a‖ + ‖b‖ + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨a', ha', hda⟩ := dense_D0.exists_dist_lt a (lt_min hδ0 one_pos)
  obtain ⟨b', hb', hdb⟩ := dense_D0.exists_dist_lt b hδ0
  refine ⟨_, hloc a' b' ha' hb', fun k => ?_⟩
  rw [dist_eq_norm] at hda hdb ⊢
  have e : ⟪a, η.Uf t k b⟫_ℂ - ⟪a', η.Uf t k b'⟫_ℂ =
      ⟪a - a', η.Uf t k b⟫_ℂ + ⟪a', η.Uf t k (b - b')⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  have h1 : ‖⟪a - a', η.Uf t k b⟫_ℂ‖ ≤ ‖a - a'‖ * ‖b‖ := by
    refine (norm_inner_le_norm (𝕜 := ℂ) (a - a') (η.Uf t k b)).trans ?_; rw [η.norm_Uf]
  have h2 : ‖⟪a', η.Uf t k (b - b')⟫_ℂ‖ ≤ ‖a'‖ * ‖b - b'‖ := by
    refine (norm_inner_le_norm (𝕜 := ℂ) a' (η.Uf t k (b - b'))).trans ?_; rw [η.norm_Uf]
  have h3 : ‖a'‖ ≤ ‖a‖ + 1 := by
    have := norm_le_insert' a' a
    have h4 : ‖a - a'‖ ≤ 1 := hda.le.trans (min_le_right _ _)
    rw [norm_sub_rev] at h4
    linarith [norm_sub_norm_le a' a]
  have h5 : ‖a - a'‖ ≤ δ := hda.le.trans (min_le_left _ _)
  have h6 : ‖b - b'‖ ≤ δ := hdb.le
  calc ‖⟪a - a', η.Uf t k b⟫_ℂ + ⟪a', η.Uf t k (b - b')⟫_ℂ‖
      ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ δ * ‖b‖ + (‖a‖ + 1) * δ := by gcongr
    _ ≤ δ * (‖a‖ + ‖b‖ + 2) := by nlinarith [norm_nonneg a, norm_nonneg b]
    _ = ε := by rw [hδ]; field_simp

/-- **Strong continuity in `k`.** -/
lemma continuous_Uf_k (t : ℝ) (b : Kf d) : Continuous fun k => η.Uf t k b := by
  rw [continuous_iff_continuousAt]
  intro k0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc := (Complex.continuous_re.comp (continuous_inner_Uf η t (η.Uf t k0 b) b)).tendsto k0
  have h0 : (⟪η.Uf t k0 b, η.Uf t k0 b⟫_ℂ).re = ‖b‖ ^ 2 := by
    have := @norm_sq_eq_re_inner ℂ (Kf d) _ _ _ (η.Uf t k0 b)
    rw [η.norm_Uf] at this
    exact this.symm
  have hc' : Tendsto (fun k => (⟪η.Uf t k0 b, η.Uf t k b⟫_ℂ).re) (𝓝 k0) (𝓝 (‖b‖ ^ 2)) := by
    have := hc; simp only [Function.comp_def] at this; rwa [h0] at this
  have hsq : Tendsto (fun k => ‖η.Uf t k b - η.Uf t k0 b‖ ^ 2) (𝓝 k0) (𝓝 0) := by
    have e : ∀ k, ‖η.Uf t k b - η.Uf t k0 b‖ ^ 2 =
        2 * ‖b‖ ^ 2 - 2 * (⟪η.Uf t k0 b, η.Uf t k b⟫_ℂ).re := by
      intro k
      rw [@norm_sub_sq ℂ, η.norm_Uf, η.norm_Uf]
      have h1 : RCLike.re (⟪η.Uf t k b, η.Uf t k0 b⟫_ℂ) = (⟪η.Uf t k0 b, η.Uf t k b⟫_ℂ).re := by
        have := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (η.Uf t k b) (η.Uf t k0 b))
        rw [Complex.conj_re] at this
        exact this.symm
      rw [h1]; ring
    simp_rw [e]
    have := (hc'.const_mul 2).const_sub (2 * ‖b‖ ^ 2)
    simpa using this
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  refine h.congr fun k => ?_
  simp [Function.comp_def, Real.sqrt_sq (norm_nonneg _)]

/-- `k ↦ U_t(k) b` as a continuous function on the circle `𝕋 = ℝ/2πℤ`. -/
def UfC (t : ℝ) (b : Kf d) : C(TT, Kf d) where
  toFun := (Uf_periodic η t b).lift
  continuous_toFun := continuous_quot_lift _ (continuous_Uf_k η t b)

lemma UfC_coe (t : ℝ) (b : Kf d) (k : ℝ) : UfC η t b (k : TT) = η.Uf t k b := rfl

lemma norm_UfC (t : ℝ) (b : Kf d) (θ : TT) : ‖UfC η t b θ‖ = ‖b‖ := by
  induction θ using QuotientAddGroup.induction_on with
  | H k => rw [UfC_coe, η.norm_Uf]

/-- The fibre function of `b ∈ 𝒦_f` is the constant `b`. -/
lemma fibL2_Kf (b : Kf d) :
    fibL2 (⟨b, Kf_le_H0 b.2⟩ : (H0 : Submodule ℂ (Hs d))) = WK 0 b := by
  rw [fibL2_apply, ← FL_single]
  congr 1
  apply (fibEquiv (d := d)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [fibEquiv_symm_apply, PhiK_single, Sh_zero]

/-- The fibre function of `𝖲^j b` is `k ↦ e^{ijk} b`. -/
lemma fibL2_Sh_Kf (j : ℤ) (b : Kf d) :
    fibL2 (⟨Sh j (b : Hs d), Sh_mem_H0 j (Kf_le_H0 b.2)⟩ : (H0 : Submodule ℂ (Hs d))) = WK j b := by
  have h := fibL2_Sh j (⟨b, Kf_le_H0 b.2⟩ : (H0 : Submodule ℂ (Hs d)))
  rw [fibL2_Kf, mulF_WK, zero_add] at h
  exact h

/-- Elements of `L²(𝕋; 𝒦_f)` are determined by their inner products with `e^{ijk} b` for local
`b ∈ 𝒦_f`. -/
lemma eq_zero_of_inner_WK {h : Lp (Kf d) 2 muT}
    (hh : ∀ (j : ℤ) (b : Kf d), (b : Hs d) ∈ Loc d → ⟪WK j b, h⟫_ℂ = 0) : h = 0 := by
  obtain ⟨f, rfl⟩ := FL_surjective h
  have hf : ∀ j, f j = 0 := by
    intro j
    refine inner_eq_zero_of_dense dense_D0 fun b hb => ?_
    have := hh j b hb
    rwa [← FL_single, LinearIsometry.inner_map_map, lp.inner_single_left] at this
  have : f = 0 := lp.ext <| funext fun j => by rw [hf j]; rfl
  rw [this, map_zero]

lemma U_mem_H0_Kf (t : ℝ) (c : Kf d) : η.U t (c : Hs d) ∈ H0 := η.U_mem_H0 t (Kf_le_H0 c.2)

lemma inner_WK_UfC (t : ℝ) (j : ℤ) {b c : Kf d} (hb : (b : Hs d) ∈ Loc d)
    (hc : (c : Hs d) ∈ Loc d) :
    ⟪WK j b, ContinuousMap.toLp 2 muT ℂ (UfC η t c)⟫_ℂ =
      ⟪(b : Hs d), η.U t (Sh (-j) (c : Hs d))⟫_ℂ := by
  rw [WK_apply, inner_toLp_E]
  set C : ℤ → ℂ := fun m => ⟪(b : Hs d), η.U t (Sh m (c : Hs d))⟫_ℂ with hC
  have hA : (b : Hs d) ∈ L0 d := Submodule.mem_inf.2 ⟨hb, Kf_le_H0 b.2⟩
  have hsum : Summable fun m => ‖C m‖ := η.corr_norm_summable hA hc t
  set F : ℤ → TT → ℂ := fun m θ => conj (fourier j θ) * (fourier (-m) θ * C m) with hF
  have hpt : ∀ θ : TT, ⟪fmono j b θ, UfC η t c θ⟫_ℂ = ∑' m : ℤ, F m θ := by
    intro θ
    induction θ using QuotientAddGroup.induction_on with
    | H k =>
      rw [fmono_apply, inner_smul_left, UfC_coe,
        η.inner_Uf hA hc (hasFib_self k b.2) (hasFib_self k c.2) t, Bond.phi, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [hF, ← ph_eq, ← fourier_coe_eq_ph]
  simp_rw [hpt]
  have hint : ∀ m, Integrable (F m) muT := by
    intro m
    refine Integrable.of_bound (C := ‖C m‖) ?_ (ae_of_all _ fun θ => ?_)
    · exact (by fun_prop : Continuous (F m)).aestronglyMeasurable
    · simp only [hF, norm_mul, RCLike.norm_conj, norm_fourier_apply, one_mul, le_refl]
  have hnorm : ∀ m, ∫ θ, ‖F m θ‖ ∂muT = ‖C m‖ := by
    intro m
    simp only [hF, norm_mul, RCLike.norm_conj, norm_fourier_apply, one_mul, integral_const,
      probReal_univ, smul_eq_mul]
  rw [← integral_tsum_of_summable_integral_norm hint (by simpa [hnorm] using hsum)]
  have hval : ∀ m, ∫ θ, F m θ ∂muT = if -m = j then C m else 0 := by
    intro m
    have e : ∀ θ, F m θ = C m * (fourier (-m) θ * conj (fourier j θ)) := fun θ => by
      simp only [hF]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_fourier_mul]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp_rw [hval]
  have e : ∀ i : ℤ, (if -i = j then C i else 0) = if i = -j then C (-j) else 0 := by
    intro i
    by_cases h : i = -j
    · subst h; simp
    · simp [h, show ¬(-i = j) by omega]
  simp_rw [e]
  rw [tsum_ite_eq]

/-- **The fibre function of `U_t b`** for `b ∈ 𝒦_f` is `k ↦ U_t(k) b`. -/
theorem fibL2_U_Kf (t : ℝ) (c : Kf d) :
    fibL2 (⟨η.U t (c : Hs d), U_mem_H0_Kf η t c⟩ : (H0 : Submodule ℂ (Hs d))) =
      ContinuousMap.toLp 2 muT ℂ (UfC η t c) := by
  -- local `c`
  have hloc : ∀ c : Kf d, (c : Hs d) ∈ Loc d →
      fibL2 (⟨η.U t (c : Hs d), U_mem_H0_Kf η t c⟩ : (H0 : Submodule ℂ (Hs d))) =
        ContinuousMap.toLp 2 muT ℂ (UfC η t c) := by
    intro c hc
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_WK fun j b hb => ?_
    rw [inner_sub_right, inner_WK_UfC η t j hb hc, ← fibL2_Sh_Kf,
      LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
    simp only []
    rw [η.U_Sh, ← inner_Sh_neg, neg_neg, sub_self]
  -- density
  set S : Set (Kf d) := {c | fibL2 (⟨η.U t (c : Hs d), U_mem_H0_Kf η t c⟩ :
      (H0 : Submodule ℂ (Hs d))) = ContinuousMap.toLp 2 muT ℂ (UfC η t c)}
  have hS : IsClosed S := by
    refine isClosed_eq ?_ ?_
    · have h1 : Continuous fun c : Kf d =>
          (⟨η.U t (c : Hs d), U_mem_H0_Kf η t c⟩ : (H0 : Submodule ℂ (Hs d))) :=
        ((η.U t).continuous.comp continuous_subtype_val).subtype_mk _
      exact (fibL2 (d := d)).continuous.comp h1
    · refine (ContinuousMap.toLp 2 muT ℂ).continuous.comp ?_
      refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun c c' => ?_)
      rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
      intro θ
      rw [dist_eq_norm, dist_eq_norm]
      induction θ using QuotientAddGroup.induction_on with
      | H k => rw [UfC_coe, UfC_coe, ← map_sub, η.norm_Uf]
  have hD : Dense S := dense_D0.mono fun c hc => hloc c hc
  have : S = Set.univ := hS.closure_eq.symm.trans hD.closure_eq
  have hc : c ∈ S := this ▸ Set.mem_univ c
  exact hc

end Kpz.Singlet
