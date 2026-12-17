import Kpz.ThermalCorrected.EdgePair

/-!
# The response of the first spin to a uniform field

At any real point the boundary susceptibility is the thermodynamic limit
of the first spin paired with the total spin of the finite interval.
Along each real affine line of spin-preserving interactions this limit
is analytic, including at a zero of the response.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d}

/-- A real boundary susceptibility. -/
def edgeResponse (η : Bond d) (β : ℝ) (q : One d) :=
  limUnder atTop fun n => (edgeProbe η β q n).re

theorem edgeResponse_limit (hz : ZeroSpin η β q) :
    Tendsto (fun n => (edgeProbe η β q n).re) atTop (𝓝 (edgeResponse η β q)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hg := edgeProbe_geometric (S:=Set.univ) (V := fun _ : Unit => η)
    (b := fun _ => β) B (fun _ _ => le_rfl) (fun _ _ => hz)
  exact hg.limit (Set.mem_univ ())

theorem edgeResponse_complex_limit (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    Tendsto (edgeProbe η β q) atTop (𝓝 (edgeResponse η β q : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (edgeResponse_limit hz)).congr
    fun n => ?_
  exact gibbs_ofReal (η.HZ_conjTranspose _ _) β (edgeMatrix_herm hq n)

theorem edgeResponse_analytic_zero (η θ : Bond d) (hq : qᴴ = q)
    (hz : ∀ x : ℝ, |x| ≤ 1 → ZeroSpin (affineBond η θ x) 1 q) :
    AnalyticAt ℝ (fun x : ℝ => edgeResponse (affineBond η θ x) 1 q) 0 := by
  have hm := (one_le_correctionBound η 1).trans (affineControl_base η θ)
  obtain ⟨B⟩ := buffer_exists hm
  have hg := edgeProbe_geometric (S := Set.Icc (-1:ℝ) 1) (V := affineBond η θ)
    (b := fun _ => 1) B (fun _ h => affineControl_line _ _ (abs_le.mpr h))
    (fun _ h => hz _ (abs_le.mpr h))
  exact open_analytic η θ (A := edgeMatrix q) (sq_nonneg ‖q‖) one_pos 1
    (Eventually.of_forall (edgeMatrix_herm hq)) (Eventually.of_forall (edgeMatrix_norm q))
    (fun _ _ => rfl) hg (fun x hx => edgeResponse_limit (hz x hx))

theorem affineBond_shift (η θ : Bond d) (a x : ℝ) :
    affineBond (affineBond η θ a) θ x = affineBond η θ (a+x) := by
  unfold affineBond
  congr 1
  change η.h + a • θ.h + x • θ.h = η.h + (a+x) • θ.h
  rw [add_smul, add_assoc]

theorem edgeResponse_analytic (η θ : Bond d) (hq : qᴴ = q)
    (hz : ∀ x : ℝ, ZeroSpin (affineBond η θ x) 1 q) :
    AnalyticOnNhd ℝ (fun x : ℝ => edgeResponse (affineBond η θ x) 1 q) Set.univ := by
  intro a _
  have he := edgeResponse_analytic_zero (affineBond η θ a) θ hq
    (fun x _ => by rw [affineBond_shift]; exact hz _)
  have h : AnalyticAt ℝ (fun x : ℝ => x-a) a := analyticAt_id.sub analyticAt_const
  rw [← sub_self a] at he
  refine (he.comp (f := fun x : ℝ => x-a) h).congr (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [affineBond_shift, add_comm a, sub_add_cancel]

end Kpz.ThermalState
