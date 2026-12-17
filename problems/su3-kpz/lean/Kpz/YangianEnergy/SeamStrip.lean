import Kpz.YangianEnergy.SeamDecay

/-!
# Imaginary-time propagation of a seam observable

When the interaction is a nearest-neighbour sum, an observable on
the first and last sites has uniform imaginary-time bounds. At every
time between zero and one it can be approximated by evolving it with
only the bonds in two short end strips.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

variable {d n : ℕ} {h : Two d} {K t : ℝ}
    {X : Obs d (n+1)} (hL : 4 ≤ n+1)

theorem strip_layers (hk : ‖h‖ ≤ K) (ht : |t| ≤ 1) (hx : endsOnly 1 X) :
    Layers (fun p => t • partialEnergy (link hL h) (p+1)) X (4*K) where
  step r := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hk' := (norm_nonneg _).trans hk
    have hs := partial_step_norm (link hL h) hk'
      (fun i => (link_norm hL h i).trans hk) (r+1)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul ht hs (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer r := by
    rw [← smul_sub, partial_step]
    apply Commute.smul_left
    apply Commute.neg_left
    refine Commute.sum_left _ _ _ fun i hi => ?_
    rw [mem_edge, distance] at hi
    have hi' : i ≠ Fin.last n := by
      rintro rfl
      simp at hi
    apply Commute.symm
    apply commute_pair
    · exact comm_loc_iff i (hx i ⟨by omega,by omega⟩)
    · exact comm_loc_iff (i+1) (hx (i+1) (by simp only [Fin.val_add_one, ite_eq_right hi']; omega))
  inner r := by
    rw [← smul_sub]
    exact ((partial_commute _ (link_band hL h h) (r+1)).smul_left t).smul_right t

def stripCost (K : ℝ) := Real.exp (2 * (2*K) + 2*(4*K)*Real.exp (4*K))

lemma stripCost_pos (K : ℝ) : 0 < stripCost K := Real.exp_pos _

variable [NeZero d]

theorem imaginary_strip (hk : ‖h‖ ≤ K) (ht : |t| ≤ 1) (hx : endsOnly 1 X)
    {p : ℕ} (hp : p ≤ n) :
    let Y := imaginary (partialEnergy (link hL h) (p+1)) t X
    endsOnly (p+1) Y ∧ ‖Y‖ ≤ 2 * stripCost K * ‖X‖ ∧
    ‖imaginary (hamiltonian hL h) t X - Y‖ ≤ stripCost K * (1/2)^p * ‖X‖ := by
  have hk' := (norm_nonneg _).trans hk
  have hs := partial_step_norm (link hL h) hk'
    (fun i => (link_norm hL h i).trans hk) 0
  rw [partial_zero, zero_sub, norm_neg] at hs
  have h₀ : ‖t • partialEnergy (link hL h) (0+1)‖ ≤ 2*K := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hs
  have he : Real.exp (2 * ‖t • partialEnergy (link hL h) (0+1)‖ + 2*(4*K)*Real.exp (4*K)) ≤
      stripCost K := by unfold stripCost; gcongr
  have hl := strip_layers hL hk ht hx
  have hb := hl.bounded p
  have hd := hl.truncation hp
  rw [imaginary_scale] at hb
  rw [imaginary_scale, imaginary_scale, partial_full] at hd
  refine ⟨Avoid.evolved (Avoid.sum _ _ fun _ hi => end_link hL h hi)
    (hx.mono fun i h => by omega) _, hb.trans ?_, hd.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      (by positivity)).trans_eq (by ring)

end Seam
end Kpz.Yangian.Periodic
