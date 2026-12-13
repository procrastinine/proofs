module

public import Squeezing.WardKernelTransfer

@[expose] public section

/-!
# Stability of the shifted imaginary-time evolution

A product of the unperturbed backward factor and the perturbed forward
factor gives a Duhamel estimate in operator norm. It depends on the source
strength and the lower spectral edge, uniformly in the upper edge.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity HybridGibbs ChainOperators Filter
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q : Op N} {E τ : ℝ}

theorem field_edge (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (Q : Op N) (u : ℝ) (v : Space N) :
    (E - |u| * ‖Q‖) * ‖v‖^2 ≤ expval (field H Q u) v := by
  have h := le_abs_self (u * expval Q v)
  rw [abs_mul] at h
  rw [field_form]
  linarith only [hE v, h.trans (mul_le_mul_of_nonneg_left (abs_form_bound Q v) (abs_nonneg _))]

theorem weight_field_bound (hH : H.toLinearMap.IsSymmetric) (hQ : Q.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hτ : 0 ≤ τ) (u : ℝ) :
    ‖weight (field H Q u) E τ‖ ≤ Real.exp (τ * (|u| * ‖Q‖)) := by
  simpa using! weight_bound (field_symmetric hH hQ u) E hτ (field_edge hE Q u)

theorem weight_exp (H : Op N) (E t : ℝ) :
    weight H E t = NormedSpace.exp (t • (-above H E)) := by
  rw [weight, neg_smul, Complex.coe_smul, smul_neg]

theorem weight_zero (H : Op N) (E : ℝ) : weight H E 0 = 1 := by simp [weight_exp]

private theorem backward_weight (H : Op N) (E t s : ℝ) :
    HasDerivAt (fun r => weight H E (t-r))
      (weight H E (t-s) * above H E) s := by
  have hl : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
    simpa using! (hasDerivAt_const s t).sub (hasDerivAt_id' s)
  simpa [Function.comp_def, weight_exp, mul_neg] using! (hasDerivAt_exp_smul_const (-above H E)
    (t-s)).scomp s hl

private theorem forward_weight (H : Op N) (E s : ℝ) :
    HasDerivAt (fun r => weight H E r) ((-above H E)*weight H E s) s := by
  simpa only [weight_exp] using! hasDerivAt_exp_smul_const' (-above H E) s

theorem weight_drift (hH : H.toLinearMap.IsSymmetric) (hQ : Q.toLinearMap.IsSymmetric)
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v) (hτ : 0 ≤ τ) (u : ℝ) :
    ‖weight (field H Q u) E τ - weight H E τ‖ ≤
      τ * (|u| * ‖Q‖) * Real.exp (τ * (|u| * ‖Q‖)) := by
  let A (s : ℝ) := weight H E (τ-s)
  let B (s : ℝ) := weight (field H Q u) E s
  let f (s : ℝ) := A s * B s
  let d (s : ℝ) := A s * ((u:ℂ) • Q) * B s
  have df (s : ℝ) : HasDerivAt f (d s) s := by
    have hd := (backward_weight H E τ s).mul (forward_weight (field H Q u) E s)
    convert! hd using 1
    change A s * ((u : ℂ) • Q) * B s =
      (A s * above H E) * B s + A s * ((-above (field H Q u) E)*B s)
    apply ContinuousLinearMap.ext
    intro v
    change A s ((u:ℂ) • Q (B s v)) = A s (above H E (B s v)) +
      A s (-(above (field H Q u) E (B s v)))
    rw [← map_add]
    congr 1
    change (u:ℂ) • Q (B s v) = (H (B s v) - (E:ℂ) • B s v) +
      -(H (B s v) - (u:ℂ) • Q (B s v) - (E:ℂ) • B s v)
    abel
  have bound (s : ℝ) (hs : s ∈ Set.Ico 0 τ) :
      ‖d s‖ ≤ |u| * ‖Q‖ * Real.exp (τ * (|u| * ‖Q‖)) := by
    have hl : ‖A s‖ ≤ 1 := weight_contraction hH (sub_nonneg.mpr hs.2.le) hE
    have hr : ‖B s‖ ≤ Real.exp (τ * (|u| * ‖Q‖)) := by
      refine (weight_field_bound hH hQ hE hs.1 u).trans ?_
      gcongr
      exact hs.2.le
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ?_ hr (norm_nonneg _) (by positivity)
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (one_mul _).le
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=τ) (f:=f) (f':=d) (fun s _ => (df s).hasDerivWithinAt)
    bound τ (Set.right_mem_Icc.mpr hτ)
  simp only [f, A, B, sub_self, sub_zero, weight_zero, one_mul, mul_one] at h
  exact h.trans_eq (by ring)

end Squeezing.Ward
