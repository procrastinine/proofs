import Kpz.ThermalCorrected.CompletedPair

/-!
# Endpoint measurements in a completed interval

Completing the final site leaves both the first-site susceptibility
and its measurement by the spin to the left of the central cut
unchanged in the limit.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

variable {d : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β : ℝ}

lemma site_zero_first (hq : qᴴ = q) :
    FirstTerm (fun n => loc (0 : Fin (n+1)) q) q 0 := by
  simpa only [Complex.ofReal_one,one_smul] using FirstTerm.scaled 1 hq

theorem completed_first (hp : pᴴ = p) (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    Tendsto (fun n => gibbs (η.HZ 0 (n+1) + loc (Fin.last n) p) β
      (loc 0 q * ∑ i : Fin (n+1), loc i q)) atTop
      (𝓝 (edgeResponse η β (fun n => loc (0:Fin (n+1)) q) q:ℂ)) := by
  have h := (sum_last_change hp hz (fun _ => univ) (fun _ _ => 0) (fun _ i => i)
    (fun _ _ _ => Nat.zero_le _)).add (edgeResponse_complex_limit hq hz (site_zero_first hq))
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [edgeProbe,edgeMatrix_value,Matrix.mul_sum,sub_add_cancel]

lemma completed_mixed (hp : pᴴ = p) (hz : ZeroSpin η β q)
    (j : ∀ n, Fin (n+1)) :
    Tendsto (fun i => gibbs (η.HZ 0 (2*i+1) + loc (Fin.last (2*i)) p) β
      (left (centralCut i) q * loc (j (2*i)) q) -
      gibbs (η.HZ 0 (2*i+1)) β (left (centralCut i) q * loc (j (2*i)) q)) atTop (𝓝 0) := by
  let I (n : ℕ) := Iio (⟨min (n/2+1) n, by omega⟩ : Fin (n+1))
  have hx : ∀ n, ∀ i ∈ I n, 2*i.val ≤ n+2 := by
    intro n i hi
    simp only [I,mem_Iio,Fin.lt_def] at hi
    omega
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro i; dsimp; omega) tendsto_id
  refine ((sum_last_change hp hz I (fun _ i => i) (fun n _ => j n) hx).comp ht).congr fun i => ?_
  have he : I (2*i) = Iio (centralCut i) := by
    simp only [I,centralCut,Nat.mul_div_cancel_left _ (by norm_num : (0:ℕ) < 2)]
  simp only [Function.comp_apply,he,left,Finset.sum_mul]

theorem completed_end_difference (hp : pᴴ = p) (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    Tendsto (fun i => gibbs (η.HZ 0 (2*i+1) + loc (Fin.last (2*i)) p) β
      (left (centralCut i) q * (loc 0 q - loc (Fin.last (2*i)) q))) atTop
      (𝓝 (edgeResponse η β (fun n => loc (0:Fin (n+1)) q) q:ℂ)) := by
  let V := fun n => loc (Fin.last n) q
  have hw := site_zero_first hq
  have hv : LastSites V 0 ‖q‖ := by
    constructor
    · intro n _
      exact loc_after (Fin.last n) q
    · intro n _
      exact norm_loc_op_le _ _
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro i; dsimp; omega) tendsto_id
  have h := ((edgeResponse_complex_limit hq hz hw).comp ht).sub
      (edgeLoss_tendsto hz hw.toFirstSites hv)
  have h' := h.add ((completed_mixed hp hz (fun _ => 0)).sub (completed_mixed hp hz Fin.last))
  rw [sub_zero,sub_zero,add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hx := edgeLoss_value (V:=V) η β q hw.toFirstSites (k:=centralCut i)
    (hw.spin _ (Nat.zero_le _)) (Nat.zero_le _) (by simp only [centralCut]; omega)
  rw [Function.comp_apply,← hx,Matrix.mul_sub,gibbs_sub,gibbs_sub]
  unfold V
  abel


end Kpz.ThermalState
