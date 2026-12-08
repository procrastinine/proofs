import Kpz.Experiment.MeasurementCharge
import Kpz.Experiment.MeasurementSpectrum
import Kpz.Experiment.FiniteChain
import Kpz.Experiment.CurrentLimit

/-! The variance of the actual open-chain transfer and its infinite-volume limit. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Topology
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Setting Kpz.Transport
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

def finiteTransferLaw (hH : qᴴ=q) (N : ℕ) (t : ℝ) : Measure ℝ :=
  chargeLaw (leftCharge_hermitian hH N) (spinUnitary d (2*N) (-t))

theorem finiteTransferLaw_prob (hH : qᴴ=q) (N : ℕ) (t : ℝ) :
    IsProbabilityMeasure (finiteTransferLaw hH N t) :=
  chargeLaw_prob _ (Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary _))

theorem finiteTransferLaw_centered (hH : qᴴ=q) (N : ℕ) (t : ℝ) :
    ∫ j, j ∂finiteTransferLaw hH N t = 0 :=
  chargeLaw_centered _ (Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary _))
    (Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary _))

/-- The charge transferred through the middle bond of the open chain `[1-N, N]`: the swap-bond case
of `Kpz.Setting.Bond.frameTransfer_eq`. -/
theorem finite_charge_change (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (hN : 0<N) (t : ℝ) :
    emb (1-(N:ℤ)) (2*N) (leftCharge q N - heisenberg t (leftCharge q N)) =
      ∫ u in (0:ℝ)..t, UΛ (1-(N:ℤ)) (2*N) u (jv q 0) := by
  have hQ : emb (1-(N:ℤ)) (2*N) (leftCharge q N) = qL q (1-(N:ℤ)) N := by
    rw [leftCharge, prefixCharge, emb_sum, qL]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (by rw [Finset.mem_range] at hi; omega), emb_loc]
  have h := (swapBond d).frameTransfer_eq (swap_conserves q) hN t
  simp only [Bond.frameTransfer, jv_swap] at h
  rw [emb_sub, ← UΛ_emb_heisenberg, hQ]
  exact h.symm

theorem finiteTransferLaw_second (hH : qᴴ=q) (N : ℕ) (hN : 0<N) (t : ℝ) :
    ∫ j, j^2 ∂finiteTransferLaw hH N t = ‖∫ u in (0:ℝ)..t, UΛ (1-(N:ℤ)) (2*N) u (jv q 0)‖^2 := by
  rw [finiteTransferLaw, chargeLaw_second _ (Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary _))
    (Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary _)), ← finite_charge_change q N hN t, norm_emb]
  rw [spinUnitary_adjoint, neg_neg, card_Cfg]
  unfold nrmA heisenberg
  rw [Real.sq_sqrt]
  exact div_nonneg (by rw [trace_adjoint_mul_re]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _) (by positivity)

theorem finiteTransferLaw_second_limit (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) :
    Tendsto (fun N => ∫ j, j^2 ∂finiteTransferLaw hH N t) atTop
      (𝓝 (chi q * ∑' x : ℤ, |(x:ℝ)| * ct q t x)) := by
  rw [← norm_Nt_sq hH h0 htr t]
  apply ((tendsto_integrated_bond_current q t).norm.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (finiteTransferLaw_second hH N hN t).symm
end Kpz.Experiment
