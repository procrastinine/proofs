module

public import Kpz.Profile.WaveSchurStrong
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Uniqueness and exact diagonalization of the circle evolution

The difference of two strong solutions can be tested against any input
vector. Iterating the resulting bounds gives factorial decay at every
fixed time, without differentiating an operator norm.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

theorem factorial_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} (hf : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici 0) x) (h₀ : f 0 = 0)
    {C B : ℝ} {m : ℕ} (h : ∀ x, 0 ≤ x → ‖f' x‖ ≤ C * ((C*x)^m / m.factorial) * B)
    {t : ℝ} (ht : 0 ≤ t) : ‖f t‖ ≤ (C*t)^(m+1) / (m+1).factorial * B := by
  have hc : ContinuousOn f (Icc 0 t) :=
    fun x hx => (hf x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hd : ∀ x ∈ Ico 0 t, HasDerivWithinAt f (f' x) (Ici x) x :=
    fun x hx => (hf x hx.1).mono (Ici_subset_Ici.mpr hx.1)
  let p := fun y : ℝ => (C*y)^(m+1) / (m+1).factorial * B
  have hp : ∀ x, HasDerivAt p (C * ((C*x)^m / m.factorial) * B) x := by
    intro x
    apply (((((hasDerivAt_id' x).const_mul C).pow (m+1)).div_const
      ((m+1).factorial : ℝ)).mul_const B).congr_deriv
    rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hc hd
    (show ‖f 0‖ ≤ p 0 by simp [h₀,p]) hp (fun x hx => h x hx.1) ⟨ht,le_rfl⟩

section Lipschitz

variable {E : Type*} [NormedRing E] {X Y : E} {L : ℝ}

private lemma bracket_norm (X Y : E) : ‖bracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  refine (norm_sub_le (X*Y) (Y*X)).trans ?_
  linarith [norm_mul_le X Y, norm_mul_le Y X]

private lemma bracket_lipschitz (Z : E) (hx : ‖X‖ ≤ L) (hy : ‖Y‖ ≤ L) :
    ‖bracket (X*Z*X) Z - bracket (Y*Z*Y) Z‖ ≤ 4 * L * ‖Z‖^2 * ‖X-Y‖ := by
  have hk : X*Z*X - Y*Z*Y = (X-Y)*Z*X + Y*Z*(X-Y) := by noncomm_ring
  have hm : ‖X*Z*X - Y*Z*Y‖ ≤ 2 * L * ‖Z‖ * ‖X-Y‖ := by
    rw [hk]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (norm_mul_le ((X-Y)*Z) X).trans
      (mul_le_mul (norm_mul_le (X-Y) Z) hx (norm_nonneg _) (by positivity))
    have h₂ := (norm_mul_le (Y*Z) (X-Y)).trans
      (mul_le_mul_of_nonneg_right ((norm_mul_le Y Z).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) (norm_nonneg _))
    linarith
  rw [show bracket (X*Z*X) Z - bracket (Y*Z*Y) Z = bracket (X*Z*X - Y*Z*Y) Z by
    simp only [bracket,sub_mul,mul_sub]; abel]
  refine (bracket_norm _ Z).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg Z)).trans_eq (by ring)

theorem flow_lipschitz [NormedAlgebra ℝ E] [StarRing E] (Z : E)
    (hx : ‖X‖ ≤ L) (hy : ‖Y‖ ≤ L) :
    ‖flow Z X - flow Z Y‖ ≤ (2*L*(‖Z‖^2 + ‖star Z‖^2)) * ‖X-Y‖ := by
  rw [flow,flow, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2),
    sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ)≤1/2)).trans ?_
  linarith [bracket_lipschitz Z hx hy,bracket_lipschitz (star Z) hx hy]

end Lipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma strong_zero {T T' : ℝ → Op H} {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : ∀ x, 0 ≤ x → StrongDeriv T (T' x) x) (h₀ : T 0 = 0)
    (hT : ∀ x, 0 ≤ x → ‖T x‖ ≤ B) (hT' : ∀ x, 0 ≤ x → ‖T' x‖ ≤ C * ‖T x‖)
    {t : ℝ} (ht : 0 ≤ t) : T t = 0 := by
  have hs : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → ‖T x‖ ≤ (C*x)^m / m.factorial * B := by
    intro m
    induction m with
    | zero => simpa using hT
    | succ m ih =>
      intro x hx
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [mul_assoc]
      refine factorial_step (fun y hy => hd y hy v) (by simp [h₀]) ?_ hx
      intro y hy
      refine ((T' y).le_opNorm v).trans ?_
      refine (mul_le_mul_of_nonneg_right ((hT' y hy).trans
        (mul_le_mul_of_nonneg_left (ih y hy) hc)) (norm_nonneg v)).trans_eq ?_
      ring
  have ht' := (Real.summable_pow_div_factorial (C*t)).tendsto_atTop_zero.mul_const B
  rw [zero_mul] at ht'
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht' (fun m => hs m t ht))

variable [CompleteSpace H] {K R W : ℝ → Op H} {Z J : Op H}

theorem flow_unique {L : ℝ} (hK : ∀ x, 0 ≤ x → ‖K x‖ ≤ L) (hR : ∀ x, 0 ≤ x → ‖R x‖ ≤ L)
    (hdK : ∀ x, 0 ≤ x → StrongDeriv K (flow Z (K x)) x)
    (hdR : ∀ x, 0 ≤ x → StrongDeriv R (flow Z (R x)) x)
    (h₀ : K 0 = R 0) {t : ℝ} (ht : 0 ≤ t) : K t = R t := by
  have hl := (norm_nonneg _).trans (hK 0 le_rfl)
  refine sub_eq_zero.mp (strong_zero (T := fun x => K x - R x)
    (T' := fun x => flow Z (K x) - flow Z (R x))
    (by positivity : 0 ≤ L+L) (by positivity : 0 ≤ 2*L*(‖Z‖^2 + ‖star Z‖^2))
    (fun x hx v => (hdK x hx v).sub (hdR x hx v)) (sub_eq_zero.mpr h₀) ?_ ?_ ht)
  · exact fun x hx => (norm_sub_le _ _).trans (add_le_add (hK x hx) (hR x hx))
  · exact fun x hx => flow_lipschitz Z (hK x hx) (hR x hx)

variable [Nontrivial H] {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
  (φ : Blocks A →⋆ₐ[ℝ] Op H)

omit [Nontrivial H] in
lemma sign_unitary : φ (sign A) ∈ unitary (Op H) := by
  rw [Unitary.mem_iff, ← map_star, sign_star, ← map_mul,sign_square,map_one]
  exact ⟨rfl,rfl⟩

/-- Once the shift and the derivative of the basis are known, both the
    involution and its response at every length follow from the initial
    value. Only strong derivatives are used. -/
theorem diagonalization {U B C : ℝ → A}
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H))
    (hz : ∀ t, 0 ≤ t → star (W t) * Z * W t = φ (shift (U t) (B t) (C t)))
    (hj : ∀ t, 0 ≤ t → star (W t) * J * W t = φ (flip A))
    (hb : ∀ t, 0 ≤ t → IsSelfAdjoint (B t)) (hc : ∀ t, 0 ≤ t → IsSelfAdjoint (C t))
    (hd : ∀ t, 0 ≤ t → StrongDeriv W (W t * φ (rotation (U t) (B t) (C t))) t)
    (hK : ∀ t, 0 ≤ t → ‖K t‖ ≤ 1)
    (hdK : ∀ t, 0 ≤ t → StrongDeriv K (flow Z (K t)) t)
    (h₀ : K 0 = W 0 * φ (sign A) * star (W 0)) {t : ℝ} (ht : 0 ≤ t) :
    K t = W t * φ (sign A) * star (W t) ∧
    response J Z (K t) = W t * φ (diagonal (B t) (C t)) * star (W t) := by
  have hR : ∀ x, 0 ≤ x → ‖W x * φ (sign A) * star (W x)‖ ≤ 1 :=
    fun x hx => (CStarRing.norm_of_mem_unitary (sign_unitary (transport φ (hw x hx)))).le
  have h := flow_unique (R := fun x => W x * φ (sign A) * star (W x)) hK hR hdK
    (fun x hx => transported_deriv φ hw hx (hz x hx) (hb x hx) (hc x hx) (hd x hx)) h₀ ht
  exact ⟨h, h ▸ transport_response φ (hw t ht) (hz t ht) (hj t ht)⟩

end Kpz.Profile.Schur
