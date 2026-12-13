module

public import Mbl.Limits.Mean
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interchanging the volume and time limits

Assume convergence at each fixed time on a single tested vector.
Projection need not commute with this limit. Its squared norm loss
is exactly the asymptotic squared distance between the two conserved
components. This uses no convergence hypothesis on other vectors
and no spectral gap at zero.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Dynamics

variable (D : Dynamics E)

lemma mean_inner (a b : ℝ) (x y : E) :
    ⟪y, D.mean a b x⟫_ℂ = (b - a)⁻¹ • ∫ t in a..b, ⟪y, D.U t x⟫_ℂ := by
  let L := (innerSL ℂ y).restrictScalars ℝ
  change L ((b - a)⁻¹ • ∫ t in a..b, D.U t x) = _
  rw [L.map_smul, ← L.intervalIntegral_comp_comm
    ((D.continuous x).intervalIntegrable a b)]
  rfl

lemma mean_conserved {a b : ℝ} (hab : a < b) (x : E) :
    ⟪D.conserved x, D.mean a b x⟫_ℂ = (D.memory x : ℂ) := by
  have he (t : ℝ) : ⟪D.conserved x, D.U t x⟫_ℂ = (D.memory x : ℂ) := by
    rw [← inner_conj_symm, D.inner_invariant, Complex.conj_ofReal]
  simp only [mean_inner, he, intervalIntegral.integral_const, inv_smul_smul₀ (sub_ne_zero.mpr hab.ne')]

/-- Quantitative comparison using any finite observation window. -/
theorem comparison (F : Dynamics E) {a b : ℝ} (hab : a < b) (x : E) :
    |‖F.conserved x - D.conserved x‖ ^ 2 - (D.memory x - F.memory x)| ≤
      2 * ‖x‖ * ‖F.mean a b x - D.conserved x‖ := by
  have he : ‖F.conserved x - D.conserved x‖ ^ 2 - (D.memory x - F.memory x) =
      2 * (⟪F.conserved x, F.mean a b x - D.conserved x⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_sub_right, F.mean_conserved hab, Complex.sub_re,
      Complex.ofReal_re, memory, memory, RCLike.re_to_complex]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (F.norm_conserved x)
      (norm_nonneg _)))) (by norm_num)

variable {D} {F : ℕ → Dynamics E} {x : E}

/-- The volume limit on one orbit, in the common Hilbert space. -/
def Converges (F : ℕ → Dynamics E) (D : Dynamics E) (x : E) : Prop :=
  ∀ t, Tendsto (fun n => (F n).U t x) atTop (𝓝 (D.U t x))

namespace Converges

variable (h : Converges F D x)

omit [CompleteSpace E] in
include h in
theorem mean {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => (F n).mean a b x) atTop (𝓝 (D.mean a b x)) := by
  simp only [Dynamics.mean, intervalIntegral.integral_of_le hab]
  refine (tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc a b)) (f := fun t => D.U t x) (fun _ => ‖x‖)
    (fun n => ((F n).continuous x).aestronglyMeasurable) (integrable_const _) ?_ ?_).const_smul
      (b - a)⁻¹
  · exact fun n => Eventually.of_forall fun t => ((F n).U t).norm_map x |>.le
  · exact Eventually.of_forall h

include h in
/-- The difference of the two sides tends to zero, even when the
sequence of finite memory weights does not converge. -/
theorem loss_identity :
    Tendsto (fun n => ‖(F n).conserved x - D.conserved x‖ ^ 2 -
      (D.memory x - (F n).memory x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => D.mean 0 T x) atTop (𝓝 (D.conserved x)) :=
    D.mean_ergodic (a := fun _ => 0) (b := id) (by simp only [sub_zero]; exact tendsto_id) x
  have hl : Tendsto (fun T : ℝ => 2 * ‖x‖ * ‖D.mean 0 T x - D.conserved x‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (2 * ‖x‖)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T, hT, hd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_order.mp hl).2 ε hε)).exists
  have hm := (((h.mean hT.le).sub_const (D.conserved x)).norm).const_mul (2 * ‖x‖)
  filter_upwards [(tendsto_order.mp hm).2 ε hd] with n hn
  rw [Real.dist_eq, sub_zero]
  exact (D.comparison (F n) hT x).trans_lt hn

include h in
theorem lower {p : ℝ} (hp : ∀ᶠ n in atTop, p ≤ (F n).memory x) : p ≤ D.memory x := by
  have he := h.loss_identity.const_add (D.memory x)
  rw [add_zero] at he
  refine ge_of_tendsto he ?_
  filter_upwards [hp] with n hn
  linarith [sq_nonneg ‖(F n).conserved x - D.conserved x‖]

include h in
theorem memory_iff_conserved :
    Tendsto (fun n => (F n).memory x) atTop (𝓝 (D.memory x)) ↔
      Tendsto (fun n => (F n).conserved x) atTop (𝓝 (D.conserved x)) := by
  constructor
  · intro ht
    have hs := h.loss_identity.add (ht.const_sub (D.memory x))
    simp only [sub_self, add_zero, sub_add_cancel] at hs
    have hr := hs.sqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hr
  · intro ht
    exact ht.norm.pow 2

end Converges

end Dynamics

end Mbl.Limits
