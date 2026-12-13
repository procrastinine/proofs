module

public import Squeezing.WardDuhamel
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# Undoing a congruence in the transfer approximation

The derivatives accessible from local insertions are those of an error
after multiplication on both sides by a growing exponential. Undoing the
congruence introduces a coefficient proportional to the norm of the
first derivative. The Duhamel estimate controls this correction.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q B : Op N} {E τ D R : ℝ}

/-- Error with the two half-interval propagators removed. The transfer
T and the target evolution both include the reference energy shift. -/
def relativeError (H Q B : Op N) (E τ : ℝ) (T : ℝ → Op N) (u : ℝ) : Op N :=
  weight (field H B u) E (-(τ/2)) * (T u - weight (field H Q u) E τ) *
    weight (field H B u) E (-(τ/2))

theorem weight_cancel (H : Op N) (E τ : ℝ) : weight H E τ * weight H E (-τ) = 1 := by
  let A := τ • (-above H E)
  have hc : Commute A (-A) := by
    change A * (-A) = (-A) * A
    apply ContinuousLinearMap.ext
    intro v
    change A (-A v) = -(A (A v))
    rw [map_neg]
  have h := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
  rw [weight_exp, weight_exp, neg_smul, ← h, add_neg_cancel, NormedSpace.exp_zero]

theorem restore (H Q B : Op N) (E τ : ℝ) (T : ℝ → Op N) (u : ℝ) :
    T u - weight (field H Q u) E τ =
      weight (field H B u) E (τ/2) * relativeError H Q B E τ T u *
        weight (field H B u) E (τ/2) := by
  have h : weight (field H B u) E (-(τ/2)) * weight (field H B u) E (τ/2) = 1 := by
    simpa using! weight_cancel (field H B u) E (-(τ/2))
  rw [relativeError, ← mul_assoc, ← mul_assoc, weight_cancel, one_mul, mul_assoc, h, mul_one]

theorem second_order {F : ℝ → Op N} (hf : ContDiff ℝ 2 F) (hz : F 0 = 0)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ u : ℝ in 𝓝 0, ‖F u - (u:ℂ) • deriv F 0‖ ≤
      (‖iteratedDeriv 2 F 0‖/2 + d)*u^2 := by
  have h := (taylor_isLittleO_univ (x₀ := 0) (n := 2) hf).def hd
  filter_upwards [h] with u hu
  have he : taylorWithinEval F 2 Set.univ 0 u =
      (u:ℂ) • deriv F 0 + ((2:ℝ)⁻¹*u^2) • iteratedDeriv 2 F 0 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [hz, iteratedDerivWithin_univ, iteratedDeriv_one, Complex.coe_smul]
    exact (Complex.coe_smul u (deriv F 0)).symm
  rw [he, ← sub_sub, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hu
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (F u - (u:ℂ) • deriv F 0)
    (((2:ℝ)⁻¹*u^2) • iteratedDeriv 2 F 0) 0
  rw [sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h₁
  linarith only [hu,h₁]

private theorem three {A B C : Op N} {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) : ‖A*B*C‖ ≤ a*b*c := by
  have ha' := (norm_nonneg _).trans ha
  have hb' := (norm_nonneg _).trans hb
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ha'))
    hc (norm_nonneg _) (mul_nonneg ha' hb'))

private theorem congruence_bound {A F W B : Op N} {u k C : ℝ}
    (hw : ‖W‖ ≤ C) (hb : ‖B‖ ≤ 1) (hd : ‖W-B‖ ≤ k*|u|)
    (ha : ‖A‖ ≤ D) (hf : ‖F - (u:ℂ) • A‖ ≤ R*u^2) :
    ‖W*F*W - (u:ℂ) • (B*A*B)‖ ≤ (C^2*R + k*D*(C+1))*u^2 := by
  have he : W*F*W - (u:ℂ) • (B*A*B) =
      W*(F - (u:ℂ) • A)*W + (u:ℂ) • ((W-B)*A*W + B*A*(W-B)) := by
    apply ContinuousLinearMap.ext
    intro v
    change W (F (W v)) - (u:ℂ) • B (A (B v)) =
      W (F (W v) - (u:ℂ) • A (W v)) + (u:ℂ) •
        ((W (A (W v)) - B (A (W v))) + B (A (W v - B v)))
    simp only [map_sub, map_smul, smul_add, smul_sub]
    abel
  have hh := (norm_add_le _ _).trans (add_le_add (three hd ha hw) (three hb ha hd))
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (three hw hf hw) (mul_le_mul_of_nonneg_left hh (abs_nonneg _))).trans ?_
  rw [show |u| * (k * |u| * D * C + 1 * D * (k * |u|)) = k*D*(C+1)*u^2 from by
    rw [← sq_abs u]
    ring]
  exact le_of_eq (by ring)

/-- An estimate on the first two derivatives before restoring the
propagators gives an estimate in the ordinary operator norm afterwards. -/
theorem restored_error (hH : H.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hτ : 0 ≤ τ)
    {T : ℝ → Op N} (hf : ContDiff ℝ 2 (relativeError H Q B E τ T))
    (hz : relativeError H Q B E τ T 0 = 0)
    (hD : ‖deriv (relativeError H Q B E τ T) 0‖ ≤ D)
    (hR : ‖iteratedDeriv 2 (relativeError H Q B E τ T) 0‖ ≤ R)
    {d : ℝ} (hd : 0 < d) : ∃ A : Op N, ‖A‖ ≤ D ∧
      ∀ᶠ u : ℝ in 𝓝 0, ‖T u - weight (field H Q u) E τ - (u:ℂ) • A‖ ≤
        (R/2 + τ*‖B‖*D + d)*u^2 := by
  let F := relativeError H Q B E τ T
  let S := weight H E (τ/2)
  have ht : 0 ≤ τ/2 := by positivity
  have hs : ‖S‖ ≤ 1 := weight_contraction hH ht hE
  refine ⟨S * deriv F 0 * S, ?_, ?_⟩
  · simpa using! three hs hD hs
  let C (u : ℝ) := Real.exp (τ/2 * (|u| * ‖B‖))
  let k (u : ℝ) := τ/2 * ‖B‖ * C u
  let f (u : ℝ) := C u ^ 2 * (R/2+d/2) + k u*D*(C u+1)
  have hfc : ContinuousAt f 0 := by unfold f k C; fun_prop
  have he : f 0 = R/2 + τ*‖B‖*D + d/2 := by simp [f,k,C]; ring
  have hlim : ∀ᶠ u in 𝓝 0, f u < R/2 + τ*‖B‖*D + d :=
    hfc.eventually_lt continuousAt_const (by rw [he]; linarith)
  filter_upwards [hlim, second_order hf hz (half_pos hd)] with u hu htay
  have hw : ‖weight (field H B u) E (τ/2)‖ ≤ C u := weight_field_bound hH hB hE ht u
  have hdr : ‖weight (field H B u) E (τ/2) - S‖ ≤ k u * |u| := by
    refine (weight_drift hH hB hE ht u).trans_eq ?_
    unfold k C
    ring
  have htay' : ‖F u - (u:ℂ) • deriv F 0‖ ≤ (R/2 + d/2)*u^2 := by
    refine htay.trans ?_
    gcongr
  rw [restore H Q B E τ T u]
  exact (congruence_bound hw hs hdr hD htay').trans
    (mul_le_mul_of_nonneg_right hu.le (sq_nonneg _))

end Squeezing.Ward
