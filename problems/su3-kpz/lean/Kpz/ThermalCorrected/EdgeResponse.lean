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

variable {d m n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d} {W : ∀ n, Obs d (n+1)}

/-- Hermitian operators on the first sites of the chains that commute with the total spin. -/
structure FirstTerm (W : ∀ n, Obs d (n+1)) (q : One d) (m : ℕ) : Prop extends FirstSites W m where
  herm : ∀ n, m ≤ n → (W n)ᴴ = W n
  spin : ∀ n, m ≤ n → Commute (W n) (∑ i : Fin (n+1), loc i q)

lemma FirstTerm.matrix_herm (h : FirstTerm W q m) (hq : qᴴ = q) : ∀ᶠ n in atTop, (edgeMatrix W q n)ᴴ = edgeMatrix W q n := by
  filter_upwards [eventually_ge_atTop m] with n hn
  exact edgeMatrix_herm hq (h.herm n hn) (h.spin n hn)

omit [NeZero d] in
/-- Operators on one site that commute there also commute with the sum over the chain. -/
lemma site_total {p q : One d} (h : Commute p q) (x : Fin n) : Commute (loc x p) (∑ i : Fin n, loc i q) := by
  refine Commute.sum_right _ _ _ fun i _ => ?_
  by_cases hi : x = i
  · rw [hi]
    change loc _ _*loc _ _ = loc _ _*loc _ _
    rw [loc_mul_loc,loc_mul_loc,h.eq]
  · exact loc_comm hi p q

lemma FirstTerm.scaled (κ : ℝ) (hq : qᴴ = q) : FirstTerm (fun n => (κ:ℂ) • loc (0 : Fin (n+1)) q) q 0 where
  toFirstSites := FirstSites.scaled κ q
  herm n _ := by rw [conjTranspose_smul,conjTranspose_loc,hq,Complex.star_def,Complex.conj_ofReal]
  spin n _ := (site_total (Commute.refl q) 0).smul_left _

/-- A real boundary susceptibility. -/
def edgeResponse (η : Bond d) (β : ℝ) (W : ∀ n, Obs d (n+1)) (q : One d) :=
  limUnder atTop fun n => (edgeProbe η β W q n).re

theorem edgeResponse_limit (hz : ZeroSpin η β q) (h : FirstSites W m) :
    Tendsto (fun n => (edgeProbe η β W q n).re) atTop (𝓝 (edgeResponse η β W q)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hg := edgeProbe_geometric (S:=Set.univ) (V := fun _ : Unit => η)
    (b := fun _ => β) B (fun _ _ => le_rfl) (fun _ _ => hz) h
  exact hg.limit (Set.mem_univ ())

theorem edgeResponse_complex_limit (hq : qᴴ = q) (hz : ZeroSpin η β q) (h : FirstTerm W q m) :
    Tendsto (edgeProbe η β W q) atTop (𝓝 (edgeResponse η β W q : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (edgeResponse_limit hz h.toFirstSites)).congr' ?_
  filter_upwards [h.matrix_herm hq] with n hn
  exact gibbs_ofReal (η.HZ_conjTranspose _ _) β hn

theorem edgeResponse_analytic_zero (η θ : Bond d) (hw : FirstSites W m)
    (hz : ∀ x : ℝ, |x| ≤ 1 → ZeroSpin (affineBond η θ x) 1 q) :
    AnalyticAt ℝ (fun x : ℝ => edgeResponse (affineBond η θ x) 1 W q) 0 := by
  have hm := (one_le_correctionBound η 1).trans (affineControl_base η θ)
  obtain ⟨B⟩ := buffer_exists hm
  have hg := edgeProbe_geometric (S := Set.Icc (-1:ℝ) 1) (V := affineBond η θ)
    (b := fun _ => 1) B (fun _ h => affineControl_line _ _ (abs_le.mpr h))
    (fun _ h => hz _ (abs_le.mpr h)) hw
  have hs : ∀ᶠ n in atTop, ‖edgeMatrix W q n‖ ≤ ‖W m‖*‖q‖ * (n+1:ℝ)^1 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact edgeMatrix_norm hw hn q
  exact open_analytic η θ (A := edgeMatrix W q) (by positivity) one_pos 1
    hs
    (fun _ _ => rfl) hg (fun x hx => edgeResponse_limit (hz x hx) hw)

theorem affineBond_shift (η θ : Bond d) (a x : ℝ) :
    affineBond (affineBond η θ a) θ x = affineBond η θ (a+x) := by
  unfold affineBond
  congr 1
  change η.h + a • θ.h + x • θ.h = η.h + (a+x) • θ.h
  rw [add_smul, add_assoc]

theorem edgeResponse_analytic (η θ : Bond d) (hw : FirstSites W m)
    (hz : ∀ x : ℝ, ZeroSpin (affineBond η θ x) 1 q) :
    AnalyticOnNhd ℝ (fun x : ℝ => edgeResponse (affineBond η θ x) 1 W q) Set.univ := by
  intro a _
  have he := edgeResponse_analytic_zero (affineBond η θ a) θ hw
    (fun x _ => by rw [affineBond_shift]; exact hz _)
  have h : AnalyticAt ℝ (fun x : ℝ => x-a) a := analyticAt_id.sub analyticAt_const
  rw [← sub_self a] at he
  refine (he.comp (f := fun x : ℝ => x-a) h).congr (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [affineBond_shift, add_comm a, sub_add_cancel]

end Kpz.ThermalState
