import Kpz.Noise.Main
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The semigroup `e^{t𝓛}` of the generator of eq:noise-gen.

The operators of the ring are identified with the Euclidean space of their matrix entries
(`opEquiv`); the Hilbert--Schmidt inner product is the Euclidean one divided by the number of
configurations (`ip_eq_inner`). The generator becomes a continuous linear map `genE` of this
space, and `semi J r t = exp(t genE)`. This file proves that the series `evolution` of
`Kpz.Noise.Defs` is `semi` read back as operators (`evolution_eq`), that `t ↦ semi t x` solves
`d/dt x(t) = 𝓛 x(t)`, and that `semi t` is a contraction for `t ≥ 0` (the generator is
dissipative: `Re ⟨X, 𝓛 X⟩ ≤ 0`). -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Coordinates -/

/-- The Euclidean space of the matrix entries of the operators of the ring. -/
abbrev Crd (d L : ℕ) := EuclideanSpace ℂ (Config d L × Config d L)

/-- An operator as the vector of its matrix entries. -/
def opEquiv : Op d L ≃ₗ[ℂ] Crd d L where
  toFun X := WithLp.toLp 2 fun p => X p.1 p.2
  invFun v := Matrix.of fun w w' => v (w, w')
  map_add' X Y := by ext p; simp
  map_smul' c X := by ext p; simp
  left_inv X := by ext w w'; simp
  right_inv v := by ext p; simp

theorem opEquiv_apply (X : Op d L) (p : Config d L × Config d L) : opEquiv X p = X p.1 p.2 :=
  rfl

theorem opEquiv_symm_apply (v : Crd d L) (w w' : Config d L) :
    opEquiv.symm v w w' = v (w, w') := rfl

/-- The Hilbert--Schmidt inner product in coordinates. -/
theorem ip_eq_inner (X Y : Op d L) :
    ip X Y = ⟪opEquiv X, opEquiv Y⟫_ℂ / (d : ℂ) ^ L := by
  unfold ip ntrace
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [conjTranspose_apply, opEquiv_apply, opEquiv_apply, RCLike.inner_apply, mul_comm]
  rfl

/-- The generator in coordinates. -/
def genE (J r : ℝ) : Crd d L →L[ℂ] Crd d L :=
  LinearMap.toContinuousLinearMap
    (opEquiv.toLinearMap ∘ₗ generatorLin J r ∘ₗ opEquiv.symm.toLinearMap)

theorem genE_apply (J r : ℝ) (X : Op d L) : genE J r (opEquiv X) = opEquiv (generator J r X) := by
  simp [genE, generatorLin_apply]

theorem genE_pow_apply (J r : ℝ) (n : ℕ) (X : Op d L) :
    (genE J r ^ n) (opEquiv X) = opEquiv ((generator J r)^[n] X) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, genE_apply, ih, Function.iterate_succ_apply]

/-- The semigroup `e^{t𝓛}` in coordinates. -/
def semi (J r t : ℝ) : Crd d L →L[ℂ] Crd d L := NormedSpace.exp ((t : ℂ) • genE J r)

theorem semi_zero (J r : ℝ) : (semi J r 0 : Crd d L →L[ℂ] Crd d L) = 1 := by
  unfold semi
  rw [Complex.ofReal_zero]
  exact (congrArg NormedSpace.exp (zero_smul ℂ (genE J r : Crd d L →L[ℂ] Crd d L))).trans
    NormedSpace.exp_zero

theorem smul_genE_apply (J r : ℝ) (c : ℂ) (u : Crd d L) :
    (c • genE J r : Crd d L →L[ℂ] Crd d L) u = c • genE J r u := rfl

theorem commute_smul_genE (J r : ℝ) (a b : ℂ) :
    Commute (a • genE J r : Crd d L →L[ℂ] Crd d L) (b • genE J r) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (a • genE J r) ((b • genE J r) v) = (b • genE J r) ((a • genE J r) v)
  rw [smul_genE_apply, smul_genE_apply, smul_genE_apply, smul_genE_apply, map_smul, map_smul,
    smul_smul, smul_smul, mul_comm]

theorem mem_ball_expSeries (y : Crd d L →L[ℂ] Crd d L) :
    y ∈ Metric.eball (0 : Crd d L →L[ℂ] Crd d L)
      (NormedSpace.expSeries ℂ (Crd d L →L[ℂ] Crd d L)).radius := by
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

theorem semi_add (J r s t : ℝ) :
    (semi J r (s + t) : Crd d L →L[ℂ] Crd d L) = semi J r s * semi J r t := by
  unfold semi
  have h : ((s + t : ℝ) : ℂ) • (genE J r : Crd d L →L[ℂ] Crd d L)
      = (s : ℂ) • genE J r + (t : ℂ) • genE J r := by
    rw [Complex.ofReal_add]
    exact add_smul (s : ℂ) (t : ℂ) (genE J r : Crd d L →L[ℂ] Crd d L)
  rw [h]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (commute_smul_genE J r _ _)
    (mem_ball_expSeries _) (mem_ball_expSeries _)

theorem semi_comm (J r t : ℝ) :
    (genE J r * semi J r t : Crd d L →L[ℂ] Crd d L) = semi J r t * genE J r := by
  unfold semi
  have h1 : Commute (genE J r : Crd d L →L[ℂ] Crd d L) ((t : ℂ) • genE J r) := by
    have := commute_smul_genE (d := d) (L := L) J r 1 (t : ℂ)
    rwa [one_smul] at this
  exact h1.exp_right.eq

theorem semi_comm_apply (J r t : ℝ) (x : Crd d L) :
    genE J r (semi J r t x) = semi J r t (genE J r x) := by
  have h := congrArg (fun A : Crd d L →L[ℂ] Crd d L => A x) (semi_comm (d := d) (L := L) J r t)
  simpa only [mul_apply_eq_comp] using h

theorem smul_genE_pow_apply (J r : ℝ) (c : ℂ) (n : ℕ) (u : Crd d L) :
    ((c • genE J r) ^ n : Crd d L →L[ℂ] Crd d L) u = c ^ n • (genE J r ^ n) u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have e1 : ((c • genE J r) ^ (n + 1) : Crd d L →L[ℂ] Crd d L) u
        = ((c • genE J r) ^ n) ((c • genE J r) u) := by rw [pow_succ, mul_apply_eq_comp]
    have e2 : (genE J r ^ (n + 1) : Crd d L →L[ℂ] Crd d L) u = (genE J r ^ n) (genE J r u) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [e1, e2, smul_genE_apply, map_smul, ih, smul_smul, ← pow_succ']

theorem semi_hasSum (J r t : ℝ) (x : Crd d L) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (t : ℂ) ^ n) • (genE J r ^ n) x)
      (semi J r t x) := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ)
    ((t : ℂ) • genE (d := d) (L := L) J r)).hasSum
  have e : semi J r t = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • genE (d := d) (L := L) J r) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) _
  rw [← e] at h
  have h2 := h.mapL (ContinuousLinearMap.apply ℂ (Crd d L) x)
  convert h2 using 1
  · funext n
    change _ = ((n.factorial : ℂ)⁻¹) • (((t : ℂ) • genE J r) ^ n : Crd d L →L[ℂ] Crd d L) x
    rw [smul_genE_pow_apply, smul_smul]
  · rfl

/-- **The series `evolution` is the semigroup.** -/
theorem evolution_hasSum (J r t : ℝ) (X : Op d L) :
    HasSum (fun n : ℕ => ((t ^ n / n.factorial : ℝ) : ℂ) • (generator J r)^[n] X)
      (opEquiv.symm (semi J r t (opEquiv X))) := by
  have h := (semi_hasSum J r t (opEquiv X)).mapL
    (LinearMap.toContinuousLinearMap (opEquiv (d := d) (L := L)).symm.toLinearMap)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_smul,
    genE_pow_apply, LinearEquiv.symm_apply_apply] at h
  convert h using 2 with n
  push_cast
  ring_nf

theorem evolution_eq (J r t : ℝ) (X : Op d L) :
    evolution J r t X = opEquiv.symm (semi J r t (opEquiv X)) :=
  (evolution_hasSum J r t X).tsum_eq

theorem opEquiv_evolution (J r t : ℝ) (X : Op d L) :
    opEquiv (evolution J r t X) = semi J r t (opEquiv X) := by
  rw [evolution_eq, LinearEquiv.apply_symm_apply]

/-! ### The equation of motion -/

theorem hasDerivAt_semi (J r t : ℝ) (x : Crd d L) :
    HasDerivAt (fun s : ℝ => semi J r s x) (genE J r (semi J r t x)) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (genE J r : Crd d L →L[ℂ] Crd d L) (t : ℂ)
  have h2 := (ContinuousLinearMap.apply ℂ (Crd d L) x).hasFDerivAt.comp_hasDerivAt (t : ℂ) h1
  have h3 := HasDerivAt.scomp t h2 (Complex.ofRealCLM.hasDerivAt (x := t))
  convert h3 using 1
  all_goals first | rfl | (rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]; rfl)

theorem continuous_semi (J r : ℝ) (x : Crd d L) : Continuous fun s : ℝ => semi J r s x :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_semi J r t x).continuousAt

/-! ### Dissipativity and contraction -/

open HilbertSchmidt in
/-- The generator is dissipative: `Re ⟨X, 𝓛 X⟩ ≤ 0` for `r > 0`. -/
theorem re_ip_generator_nonpos (J r : ℝ) (hr : 0 < r) (X : Op d L) :
    (ip X (generator J r X)).re ≤ 0 := by
  have h := re_inner_resolvent J r hr.ne' 0 X
  rw [Complex.ofReal_zero, zero_smul, zero_sub, inner_neg_right, Complex.neg_re, inner_eq_ip]
    at h
  have : 0 ≤ r * ‖grad X‖ ^ 2 := by positivity
  linarith

theorem re_inner_genE_nonpos (J r : ℝ) (hr : 0 < r) (x : Crd d L) :
    (⟪x, genE J r x⟫_ℂ).re ≤ 0 := by
  obtain ⟨X, rfl⟩ := opEquiv.surjective x
  rw [genE_apply]
  have h := re_ip_generator_nonpos J r hr X
  rw [ip_eq_inner] at h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · simpa using h
    · have : IsEmpty (Config 0 L) := ⟨fun w => (w ⟨0, hL⟩).elim0⟩
      simp [PiLp.inner_apply]
  · have hpos : (0 : ℝ) < (d : ℝ) ^ L := by positivity
    have : ((d : ℂ) ^ L) = (((d : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re] at h
    exact (div_nonpos_iff.1 h).elim (fun h' => by linarith [h'.2]) fun h' => h'.1

/-- `e^{t𝓛}` is a contraction for `t ≥ 0`. -/
theorem norm_semi_le (J r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (x : Crd d L) :
    ‖semi J r t x‖ ≤ ‖x‖ := by
  set N : ℝ → ℝ := fun s => (⟪semi J r s x, semi J r s x⟫_ℂ).re with hN
  have hder : ∀ s, HasDerivAt N
      ((⟪semi J r s x, genE J r (semi J r s x)⟫_ℂ +
        ⟪genE J r (semi J r s x), semi J r s x⟫_ℂ).re) s := fun s =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_semi J r s x).inner ℂ (hasDerivAt_semi J r s x)))
  have hanti : Antitone N := by
    refine antitone_of_deriv_nonpos (fun s => (hder s).differentiableAt) fun s => ?_
    rw [(hder s).deriv, Complex.add_re, ← inner_conj_symm (genE J r (semi J r s x)),
      Complex.conj_re]
    linarith [re_inner_genE_nonpos J r hr (semi J r s x)]
  have h1 := hanti ht
  simp only [hN, semi_zero, one_apply_eq_self] at h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  norm_cast at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem opNorm_semi_le (J r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ‖(semi J r t : Crd d L →L[ℂ] Crd d L)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_semi_le J r hr ht x

end Kpz.Noise
