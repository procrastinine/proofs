import Kpz.YangianBoundary.TwistDerivative
import Kpz.YangianBoundary.EdgePair

/-!
# An exact Ward identity for every finite combination of charges

The left contribution is the endpoint observable isolated by the
pressure ratio. The second is the transported spin, whose coefficients
will be localized at the opposite end.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable [NeZero L] (x : Flows)

omit [NeZero d] in
lemma energy_coeff (L : ℕ) [NeZero L] :
    coefficients x (energy Q (plain L)) = interaction Q (plain L) x := by
  simp only [coefficients,energy_jet,interaction_sum]

theorem face_diff (L : ℕ) [NeZero L] :
    face Q L x (V.act v) - far Q L x (V.act v) =
      (1/2:ℂ) • spinDeriv (interaction Q (plain L) x) (ordered V (V.act v) L) := by
  let l := plain L
  let Y := ordered V (V.act v) L
  have he := energy_smooth Q l
  have h : response Q (loc 0 (V.act v)) l =
      fun t => carry Q l (fun _ => loc 0 (V.act v)) t + wardMap Y (energy Q l t) :=
    funext fun t => response_split Q t v L
  rw [face,← response_coeff,h,coefficients_add x (smooth_carry Q l contDiff_const)
    (smooth_linear (wardMap Y) he),coefficients_map x he,energy_coeff,wardMap_apply]
  exact add_sub_cancel_left _ _

omit [NeZero d] [NeZero L] in
lemma jet_carry {p : Fin L} (l : Word p) (A : ChainOp d L) (n : ℕ) :
    jet (carry Q l (fun _ => A)) n = ∑ i ∈ range (n+1),
      n.choose i • (jet (row Q l) i * A) * (jet (row Q l) (n-i))ᴴ := by
  have hh (i : ℕ) : jet (fun t => row Q l t * A) i = jet (row Q l) i * A :=
    iterated_linear ((LinearMap.mul ℝ (ChainOp d L)).flip A) (smooth_row Q l) i 0
  unfold carry
  rw [jet_mul ((smooth_row Q l).mul contDiff_const) (smooth_star (smooth_row Q l))]
  exact sum_congr rfl fun i _ => by
    rw [hh,jet,jet,jet,iterated_star (smooth_row Q l)]

end Kpz.Yangian.BoundaryRow
