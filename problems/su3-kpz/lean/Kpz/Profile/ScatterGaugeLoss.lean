import Kpz.Profile.ScatterGaugeSigned

/-!
# The nonlinear cost of a finite family of rows

The conditional loss of a row scales with the product of its charge
variance and its spectral denominator. The total variation in each
scale controls the sum even with repeated rows.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

variable [IsMarkovKernel κ] {r : Fin m → α → ℤ} {U : ℝ}

lemma raw_loss_bound (h : Scales x c D B ρ) (hw : ∀ i j, markDenom (x i j) ≤ U)
    (i : Fin m) (j : α) (p : ℝ) :
    rawLoss p (x i j) ≤ d*D*markVariance (x i j)*U*Dk p^2 := by
  let t := x i j
  have hs : ((t.1.2+1:ℕ):ℝ)^2 ≤ 4*markDenom t := by
    unfold markDenom rowDenom halfWidth
    nlinarith [sq_nonneg t.2, sq_nonneg (((t.1.1.val+1:ℕ):ℝ)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (t.1.2+1)) (Nat.cast_nonneg (t.1.1.val+1))]
  have hh : ((t.1.2+1:ℕ):ℝ)^2 ≤ 2*(D*markVariance t) := by
    exact hs.trans (by linarith only [show 2*markDenom t ≤ D*markVariance t from h.bounded i j])
  have hn := zero_le_one.trans (mark_denom_ge t)
  have hv := (sq_nonneg _).trans hh
  change (d:ℝ)/2 * ((t.1.2+1:ℕ):ℝ)^2 * markDenom t * Dk p^2 ≤ _
  calc
    _ ≤ (d:ℝ)/2 * (2*(D*markVariance t)) * U * Dk p^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hh (by positivity)) (hw i j) hn
        (mul_nonneg (by positivity) hv)) (sq_nonneg _)
    _ = _ := by unfold t;ring

lemma loss_integrable (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ) :
    Integrable (fun z => totalLoss J x r (p,z)) (κ p) := by
  refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  have hi : Integrable (fun z => J.loss (p,z) (x i j)) (κ p) :=
    Integrable.of_bound ((J.measurable_loss_at p).comp
      (measurable_prodMk_right (y := x i j))).aestronglyMeasurable 2
      (.of_forall fun z => by rw [Real.norm_eq_abs];exact J.loss_bound _ _)
  exact hi.const_mul _

lemma loss_scaled (h : Scales x (weights x r) D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (hh : q.IsHermitian) (ht : trace q = 0)
    (hq : q ≠ 0) :
    ∀ᵐ p ∂brillouin, (∫ z, totalLoss J x r (p,z) ∂κ p) ≤
      3*d*D*U*Dk p^2*(m*B) := by
  have h₀ (i : Fin m) (j : α) : ∀ᵐ p ∂brillouin,
      (∫ z, J.loss (p,z) (x i j) ∂κ p) ≤ rawLoss p (x i j) :=
    J.row_loss hh ht hq _ _
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h₀ i))] with p hp
  have hi (i : Fin m) (j : α) : Integrable
      (fun z => 3*|(r i j:ℝ)| *J.loss (p,z) (x i j)) (κ p) := by
    have hj : Integrable (fun z => J.loss (p,z) (x i j)) (κ p) :=
      Integrable.of_bound ((J.measurable_loss_at p).comp
        (measurable_prodMk_right (y := x i j))).aestronglyMeasurable 2
        (.of_forall fun z => by rw [Real.norm_eq_abs];exact J.loss_bound _ _)
    exact hj.const_mul _
  have hD := h.size
  let W := 3*d*D*U*Dk p^2
  have hpw : 0 ≤ W := by unfold W;positivity
  unfold totalLoss
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  calc
    _ ≤ ∑ _i : Fin m, W*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum _ fun j _ => hi i j]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.variation i) hpw)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_const_mul,weights,abs_mul,abs_of_pos (mark_variance_pos S.two_le _)]
      have he := (hp i j).trans (h.raw_loss_bound hw i j p)
      exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 3*|(r i j:ℝ)|)).trans_eq
        (by unfold W;ring)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold W
      ring

end Scales
end Kpz.Profile.Cut.Contact
