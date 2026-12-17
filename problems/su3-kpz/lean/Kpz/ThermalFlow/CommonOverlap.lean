import Kpz.YangianBoundary.StaticIsotropy
import Kpz.YangianBoundary.Static

/-!
# One possible cancellation for all spin directions

The physical coefficient is quadratic in the spin direction. Its
ratio to the squared length is independent of that direction.
Hence a single test at a fixed temperature applies simultaneously
to all nonzero spin components.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.ThermalCurrent
open scoped Topology

namespace Kpz.Yangian.RationalSquare

open Cells Periodic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0)


section

variable (Q : RationalSquare V)

omit [NeZero d] [NeZero m] in
lemma ringMoment_scale (r : ℝ) (x : Flows) (n : ℕ) :
    Q.ringMoment (r • v) x n = r^2 * Q.ringMoment v x n := by
  by_cases hn : n = 0
  · simp only [ringMoment,dite_eq_left hn,mul_zero]
  let _ : NeZero n := ⟨hn⟩
  rw [Q.ringMoment_explicit _ x rfl,Q.ringMoment_explicit _ x rfl,V.act_smul]
  simp only [crossing,segmentSpin,loc_smul,← Finset.smul_sum,smul_mul_assoc,
    Matrix.mul_smul,gibbs_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,pow_two,mul_assoc]

omit [NeZero m] in
lemma moment_scale (r : ℝ) (x : Flows) :
    Q.moment (r • v) x = r^2 * Q.moment v x := by
  exact tendsto_nhds_unique (Q.moment_factorial (r • v) x)
    ((Q.moment_factorial v x).const_mul (r^2) |>.congr'
      (Eventually.of_forall fun n => (Q.ringMoment_scale v r x n.factorial).symm))

omit [NeZero d] [NeZero m] in
lemma length_positive (hv : V.act v ≠ 0) : 0 < ∑ i, (v i)^2 := by
  have hv' : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv'
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨b,mem_univ b,sq_pos_of_ne_zero hb⟩

variable (w : Fin N → ℝ) (hw : V.act w ≠ 0)

include hv in
omit [NeZero m] in
theorem moment_ratio (x : Flows) :
    Q.moment w x = ((∑ i, (w i)^2) / (∑ i, (v i)^2)) * Q.moment v x := by
  let t := ((∑ i, (w i)^2) / (∑ i, (v i)^2))
  have ht : 0 ≤ t := div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (length_positive v hv).le
  have hs : ∑ i, ((Real.sqrt t • v) i)^2 = ∑ i, (w i)^2 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt ht,← Finset.mul_sum]
    exact div_mul_cancel₀ _ (length_positive v hv).ne'
  rw [← (Q.static_direction _ hs).1,Q.moment_scale,Real.sq_sqrt ht]

include hv in
omit [NeZero m] in
theorem susceptibility_ratio (x : Flows) :
    Q.susceptibility w x =
      ((∑ i, (w i)^2) / (∑ i, (v i)^2)) * Q.susceptibility v x := by
  let t := ((∑ i, (w i)^2) / (∑ i, (v i)^2))
  have ht : direction (Q.moment w) x (axis 0) =
      t * direction (Q.moment v) x (axis 0) := by
    unfold direction
    simp only [Q.moment_ratio v hv w]
    exact ((Q.moment_hasDerivAt v x (axis 0)).const_mul t).deriv
  rw [Q.moment_exchange,Q.moment_exchange,mul_left_comm t] at ht
  exact mul_left_cancel₀ (show -2/G.Cadj ≠ 0 by have := G.Cadj_pos; positivity) ht

include hv hw in
omit [NeZero m] in
theorem overlap_ratio (c : Flows) (β : ℝ) :
    overlap (Q.moment w) G.Cadj c β =
      ((∑ i, (w i)^2) / (∑ i, (v i)^2)) * overlap (Q.moment v) G.Cadj c β := by
  by_cases h : β = 0
  · subst β
    rw [(Q.statics w hw).trace_overlap,(Q.statics v hv).trace_overlap,Q.susceptibility_ratio v hv w]
    ring
  rw [(Q.statics w hw).potential.overlap_eq _ _ h,(Q.statics v hv).potential.overlap_eq _ _ h,
    Q.moment_ratio v hv w]
  ring

include hv hw in
omit [NeZero m] in
theorem common_overlap (c : Flows) (β : ℝ) :
    overlap (Q.moment w) G.Cadj c β = 0 ↔ overlap (Q.moment v) G.Cadj c β = 0 := by
  rw [Q.overlap_ratio v hv w hw]
  exact mul_eq_zero_iff_left (div_pos (length_positive w hw) (length_positive v hv)).ne'

end

end Kpz.Yangian.RationalSquare
