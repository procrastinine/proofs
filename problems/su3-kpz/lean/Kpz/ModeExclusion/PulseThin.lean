import Kpz.ModeExclusion.PulseOffsets

/-!
# One passage of a narrow row

After removing the paired spin cuts the gain from the long ramp is
the inverse square root of its length. Both observed spin cuts are
averaged on intervals of k sites.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

open Kpz.Profile.Optical
variable {E : Mat (ι × κ)}
  (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
  (ht : tauA D = 0)
  (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a) (hb : b < d) (hb₁ : 1 ≤ b)
  (hs : 1 ≤ s) (hu : 1 ≤ t) (hw : 2*halfWidth b t ≤ halfWidth a s)


def thinCost (S : Kpz.LaxFamily.Setting n d) (r b v : ℝ) (k m : ℕ) : ℝ :=
  (m:ℝ)⁻¹ * Real.sqrt (varianceFactor S * m * (b^2 + v^2) * (b/r)^2 *
    smallRate r b v (2*k))

omit [NeZero d] in
lemma thinCost_nonneg (S : Kpz.LaxFamily.Setting n d) (r b v : ℝ) (k m : ℕ) :
    0 ≤ thinCost S r b v k m := by unfold thinCost; positivity

lemma smallRate_mono {i j : ℕ} (r b v : ℝ) (hij : i ≤ j) :
    smallRate r b v i ≤ smallRate r b v j := by
  unfold smallRate
  gcongr

include h ht hS ha ha₁ hb hb₁ hs hu hw in
theorem Tangent.thin (z : ℕ) {j k : ℕ} (hj : j ≤ 2*k) (m L : ℕ) :
    ‖ends m L (Sh z (residual hS R W D ha ha₁ hb hb₁ v j))‖ ≤
      thinCost S (halfWidth a s) (halfWidth b t) v k m := by
  refine (ends_norm _ _ _).trans ?_
  rw [spread_shift, LinearIsometryEquiv.norm_map,spread,cutMean_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  exact (h.variance ht hS ha ha₁ hb hb₁ hs hu hw j m).trans
    (mul_le_mul_of_nonneg_left (smallRate_mono _ _ _ hj)
      (by have := varianceFactor_pos S; positivity))

omit [NeZero d] in
theorem basis_nonempty (hS : IsDefiningSU S) : (n:ℂ) ≠ 0 := by
  have hn := hS.card
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (by exact_mod_cast show (0:ℝ) < n by nlinarith))

variable (he : Eᴴ * E = 1)

include h ht hS ha ha₁ hb hb₁ hs hu hw he in
theorem Tangent.passage {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) :
    let G := R.realGate S hS ha.le ha₁ 0
    let H := W.realGate S hS hb.le hb₁ v
    let Y := observe d (ramp hS R ha₁ ha k m L)
    let r := halfWidth a s
    let A := fun i => H.Trow (spins S R G i)
    let B := spins S W H
    ‖(regular_rectangle S W hS hb.le hb₁ hu v).act Y - Y -
      edgePair k m L (field k ((n:ℂ)/r) A) (field k (2*((n:ℂ)/r)) B)‖ ≤
        thinCost S r (halfWidth b t) v k m := by
  intro G H Y r A B
  have hr := regular_rectangle S W hS hb.le hb₁ hu v
  have hn := basis_nonempty hS
  let P := pairedRow hS R W ha.le ha₁ hb.le hb₁ v
  have hc := thinCost_nonneg S r (halfWidth b t) v k m
  have hy : hr.act Y - Y = cutMean k (fun i => ends m L (Sh i ((2:ℂ)⁻¹ • P.bn D 0))) :=
    h.ramp_change hS ha ha₁ hb hb₁ hu he k m L
  rw [hy,edgePair_average,←cutMean_sub]
  refine cutMean_bound hc fun z hz => ?_
  rw [←cutMean_const hk (ends m L (Sh z ((2:ℂ)⁻¹ • P.bn D 0))),←cutMean_sub]
  refine cutMean_bound hc fun q hq => ?_
  have hp := planes_edge R W G H S hr hn (z:=z) hq m L r
  change ((n:ℂ)/r * (2*((n:ℂ)/r))) • edgePair k m L (shifted A q) (shifted B z) = _ at hp
  rw [hp,←ends_sub,←map_sub]
  exact h.thin ht hS ha ha₁ hb hb₁ hs hu hw z (show k+z-q ≤ 2*k by omega) m L

end Kpz.ModeExclusion.Quantum

