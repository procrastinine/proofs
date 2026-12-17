import Kpz.ThermalPressure.ScaleDensity
import Kpz.ThermalFlow.HierarchyUpper

/-!
# Returning the response and upper estimate to the original generators
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction.Rescale

variable {N d L n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {t : ℝ} (ht : t ≠ 0) (Q : RationalSquare V)

open Kpz.Setting Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Yangian.Cells

lemma same_moment (v : Fin N → ℝ) (c : Flows) :
    (forward ht Q).moment (t⁻¹ • v) (scales ht c) = Q.moment v c := by
  apply congrArg (limUnder atTop)
  funext n
  let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
  rw [RationalSquare.ringMoment_explicit _ _ _ rfl,
    RationalSquare.ringMoment_explicit Q _ _ rfl,same_flow,observable]

lemma scaled_overlap (v : Fin N → ℝ) (c : Flows) (β : ℝ) :
    overlap ((forward ht Q).moment (t⁻¹ • v)) (algebra G ht).Cadj (scales ht c) β =
      t^2 * overlap (Q.moment v) G.Cadj c β := by
  have he : (fun a : ℝ => (forward ht Q).moment (t⁻¹ • v) (a • scales ht c)) =
      (fun a : ℝ => Q.moment v (a • c)) := by
    funext a
    rw [← map_smul,same_moment]
  rw [overlap,he,overlap,show (algebra G ht).Cadj = t^2 * G.Cadj from rfl]
  ring

variable [NeZero d]

lemma restore {η : Bond d} {β : ℝ} {g : GibbsLimit η β} {q : One d}
    {L z : ℂ} (hz : z ≠ 0) (h : g.PhysicalResponses q (z * L)) :
    g.PhysicalResponses q L := by
  obtain ⟨c,D,hc,hd,hΛ⟩ := h
  refine ⟨c * ‖z‖, D, mul_pos hc (norm_pos_iff.mpr hz), hd, ?_⟩
  filter_upwards [hΛ] with Λ h
  obtain ⟨B,r,hB,hr,s₀,R,hk⟩ := h
  refine ⟨B,r,hB,hr,s₀,R,?_⟩
  filter_upwards [hk] with k h s hs hks
  obtain ⟨hp,hb,⟨X⟩⟩ := h s hs hks
  refine ⟨hp,hb,⟨{ X with
    v := X.v * z
    weight := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right X.weight (norm_nonneg _)
    local_response := by rw [mul_assoc]; exact X.local_response }⟩⟩

theorem restore_upper (h : (forward ht Q).HierarchyUpper) : Q.HierarchyUpper := by
  intro c m _ hc v hv β
  have hc' : width (scales ht c) + 1 ≤ m := by rw [scales_width]; exact hc
  have hv' : (representation V ht).act (t⁻¹ • v) ≠ 0 := by rw [observable]; exact hv
  have hu := h hc' _ hv' β
  rw [observable,RationalSquare.cellLimit,same_energy ht Q hc hc'] at hu
  exact hu

theorem restore_responses (h : (forward ht Q).HierarchyResponses) : Q.HierarchyResponses := by
  intro c m _ hc v hv β
  have hc' : width (scales ht c) + 1 ≤ m := by rw [scales_width]; exact hc
  have hv' : (representation V ht).act (t⁻¹ • v) ≠ 0 := by rw [observable]; exact hv
  have hr := h hc' _ hv' β
  rw [observable,RationalSquare.cellLimit,same_energy ht Q hc hc',scaled_overlap,
    Complex.ofReal_mul] at hr
  exact restore (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ht)) hr

end Kpz.Yangian.RootConstruction.Rescale
