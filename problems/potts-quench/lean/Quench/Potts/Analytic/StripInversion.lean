module

public import Quench.Potts.Analytic.InversionPolynomial
public import Quench.Potts.Analytic.StripMap
public import Quench.Potts.Analytic.StripMaximum

/-!
# Inversion of the critical Potts row

For the transfer on a finite ring the estimate applies in the whole
closed strip. The bound uses the Euclidean operator norm and includes
the rational weight at four colours.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real Matrix
open scoped Matrix.Norms.L2Operator

variable {C : Type*} [Fintype C] {l : ℝ} {z u r : ℂ} {n : ℕ}

theorem Boundary.rotate (h : Boundary C u r) {d : ℂ} (hd : ‖d‖ = 1) :
    Boundary C (d*u) (d*r) := by
  have he : star d * d = 1 := by rw [Complex.star_def, Complex.conj_mul', hd]; simp
  have hf (w : ℂ) : star (d*w) * (d*w) = star w * w := by
    rw [star_mul, mul_assoc, ← mul_assoc (star d), he, one_mul]
  constructor
  · rw [hf]
    exact h.radius
  · rw [hf, ← mul_add, hf]
    exact h.balance

theorem boundary_of_product (h : u + r = -(Fintype.card C : ℂ) * u * r)
    (h₁ : (Fintype.card C : ℂ) * (star r * r) = 1) : Boundary C u r := by
  refine ⟨h₁, ?_⟩
  rw [h, star_mul, star_mul, star_neg, card_star]
  linear_combination -(Fintype.card C : ℂ) * star u * u * h₁

theorem weight_relation (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    weight l (-z) + weight l z = -(Fintype.card C : ℂ) * weight l (-z) * weight l z := by
  have he : (Fintype.card C : ℂ) = (2 * (cos l : ℂ))^2 := by
    simpa [q] using congrArg Complex.ofReal hq
  rw [he]
  exact inversion hl hl' hz

theorem weight_unitary (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2) :
    Boundary C (weight l (-z)) (weight l z) := by
  refine boundary_of_product (weight_relation hq hl hl' (strip_mem.mpr ⟨by linarith,hz.le⟩)) ?_
  rw [Complex.star_def, Complex.conj_mul']
  have he : (Fintype.card C : ℝ) * ‖weight l z‖^2 = 1 := by
    change q C * _ = _
    rw [hq, ← mul_pow, weight_edge hl hl' hz, one_pow]
  exact_mod_cast he

theorem scaled_unitary (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2) :
    Boundary C (-scaled l (-z)) (scaled l z) := by
  have h := weight_unitary hq hl hl' hz
  have he := scale_edge hz
  have hn := norm_ne_zero_iff.mp (ne_of_eq_of_ne he one_ne_zero)
  have hm : z ∈ strip := strip_mem.mpr ⟨by linarith,hz.le⟩
  rw [← scaled_mul l hm, ← scaled_left l hm] at h
  simpa only [inv_mul_cancel_left₀ hn] using
    h.rotate (d := (scale z)⁻¹) (by simp [he])

variable [DecidableEq C]

def quotient (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (l : ℝ) (z : ℂ) :
    Matrix (Word C n) (Word C n) ℂ :=
  errorPolynomial C n (-scaled l (-z)) (scaled l z)

theorem quotient_diff (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ)
    (hl : 0 ≤ l) (hl' : l < π/2) : DifferentiableOn ℂ (quotient C n l) strip := by
  have h := scaled_diff hl hl'
  have k : DifferentiableOn ℂ (fun z => -scaled l (-z)) strip :=
    (h.comp differentiableOn_id.neg (fun _ hz => strip_neg hz)).neg
  have e := (error_diff C n).comp_differentiableOn (k.prodMk h)
  unfold quotient
  simpa only [Function.comp_def] using e

theorem quotient_bound (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ)
    (hl : 0 ≤ l) (hl' : l < π/2) :
    ∃ M : ℝ, ∀ z ∈ strip, 1 ≤ π/2 * |z.im| → ‖quotient C n l z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ × ℂ) (cos l)⁻¹).exists_bound_of_continuousOn
    (error_diff C n).continuous.continuousOn
  refine ⟨M, fun z hz hn => hM (-scaled l (-z), scaled l z) ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_neg]
  exact max_le (scaled_bound hl hl' (strip_neg hz) (by simpa using hn)) (scaled_bound hl hl' hz hn)


variable [Nonempty C]

theorem quotient_norm (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    ‖quotient C n l z‖ ≤ (Fintype.card C : ℝ) - 1 := by
  refine strip_max (quotient_diff C n hl hl') (quotient_bound C n hl hl') ?_ ?_ hz
  · intro w hw
    have h := scaled_unitary (z := -w) hq hl hl' (by simp [hw])
    apply left_edge hn
    simpa using h.rotate (d := -1) (by simp)
  · exact fun w hw => right_edge hn (scaled_unitary hq hl hl' hw)

/-- The strip inversion estimate on the actual periodic transfer. -/
theorem strip_inversion (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip) :
    ‖(transfer C (finRotate n) (weight l (-z)))ᵀ * transfer C (finRotate n) (weight l z) - 1‖ ≤
      ((Fintype.card C : ℝ) - 1) * ‖Complex.tan ((π/2 : ℝ) * z)‖^(2*n) := by
  change ‖remainder C n (weight l (-z)) (weight l z)‖ ≤ _ * ‖scale z‖^(2*n)
  rw [error_eq hn (weight_relation hq hl hl' hz), ← scaled_left l hz, ← scaled_mul l hz,
    error_scale, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (quotient_norm hn hq hl hl' hz) (by positivity)
end Quench.Potts.Inversion
end
