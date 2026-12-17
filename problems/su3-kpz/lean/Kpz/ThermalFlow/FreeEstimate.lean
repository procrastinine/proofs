import Kpz.ThermalFlow.RotatingEntry

/-!
# A uniform estimate on the free outgoing current

The length to the right of the cut does not occur in this estimate.
The only state hypotheses required by the mean bound are positivity,
normalization and rotation invariance of a prefix marginal.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


variable [NeZero d] [Nonempty α] {F : Fin N → One d}
    {η : Bond d} {R : Gate α d} {q : One d} {Q : Mat α} {H : Train η R}

theorem free_estimate (hc : η.Conserves q)
    (hr : Commute R.R (auxHom α _ Q + siteHom α _ q))
    (h : ConservedRotations η R F A.T)
    (he : RotatingEntry F A H) (β : ℝ) (x k p : ℕ) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (ha : ∀ P : Obs d (x+1), 0 ≤ P → ntr P = 1 →
      (∀ i, Commute P (sumSpin (F i) (x+1))) → Mean P (Set.range A.T) R.Ug M L) :
    let n := x+1+(k+1)
    let l : ℝ := ↑(x+1:ℕ)
    ‖contract (freeState η β n) (swept (R.pow p) (padL d 0 n x 2 (η.jcur2 q)))‖ ≤
      (p*M) * (2*(p*H.B)*(‖q‖*l)) +
      (p*L) * (4*(p*H.B)*entryCost F (x+1)*(2*(‖q‖*l))) := by
  let P := marginal 0 (x+1) (freeState η β (x+1+(k+1)))
  have hj : 0+(x+1) ≤ x+1+(k+1) := by omega
  have hi : RotationInvariant η R P := (RotationInvariant.free _ _ _ _).marginal hj
  have hx : Mean P (Set.range A.T) R.Ug M L := by
    intro γ _ _ _ f
    exact ha P (marginal_nonnegative (freeState_nonnegative ..) hj)
      (marginal_normalized (freeState_normalized ..) hj)
      (fun i => hi _ _ (h.conserved i) (h.rotates i)) f
  have hb := (H.local_term x false).nonneg
  have hE := entryCost_nonneg F (x+1)
  have hy := stack_mean H (slow_sweep h x) (slow_entry h x)
    (slow_correction he x) hE (hi _ _ hc hr) hm hx p
  rw [← free_current (H.stackTrain p) (he.fixed.stackTrain p) hc β x k] at hy
  refine hy.trans ?_
  have hq : ‖sumSpin q (x+1)‖ ≤ ‖q‖*(↑(x+1:ℕ):ℝ) := norm_loc_sum q univ
  gcongr

end Kpz.ThermalFlow
