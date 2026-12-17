import Kpz.ModeExclusion.PulsePrediction
import Kpz.ModeExclusion.PulseLag

/-!
# A contraction of register spins at different cuts

Summing over the physical Lie algebra makes the coincident observable
invariant. This allows a resolvent estimate after the delay has elapsed,
while the conditional prediction before that time is geometric.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s)
  (W : RectangleModule κ d b t) {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

variable (G : Gate ι d) (H : Gate κ d) {x : Hs d}

def planes (j : ℕ) : Hs d :=
  ∑ i, feed H (W.action (S.V.T i)) (G.bn (R.action (S.V.T i)) (-(j:ℤ)))

def amplitude : ℝ :=
  ∑ i, normalizedHS (W.action (S.V.T i)) * normalizedHS (R.action (S.V.T i))

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma amplitude_nonneg : 0 ≤ amplitude S R W :=
  sum_nonneg fun _ _ => mul_nonneg (normalizedHS_nonneg _) (normalizedHS_nonneg _)

lemma planes_support (hu : Regular H.Trow) (j : ℕ) :
    planes S R W G H j ∈ HL (Set.Iic 0) :=
  Submodule.sum_mem _ fun _ _ => feed_support H _ (Past.delay G _ j) hu

lemma planes_bound (hu : Regular H.Trow) (j : ℕ) :
    ‖planes S R W G H j‖ ≤ amplitude S R W :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
    (feed_bound H _ (Past.delay G _ j) hu).trans
      (mul_le_mul_of_nonneg_left (G.norm_bn_le _) (normalizedHS_nonneg _)))

private lemma bn_total (A : Fin n → Mat ι) (z : ℤ) (p : Finset (Fin n)) :
    ∑ i ∈ p, G.bn (A i) z = G.bn (∑ i ∈ p, A i) z := by
  induction p using Finset.induction_on with
  | empty =>
    have hz : G.bn 0 z = 0 := by simpa using bn_smul G 0 0 z
    simp [hz]
  | @insert i p h ih => rw [sum_insert h, sum_insert h, ih, bn_add]

lemma planes_zero (hu : Regular H.Trow) :
    planes S R W G H 0 = (2:ℂ)⁻¹ • (directed G H).bn (mixed S R W) 0 := by
  simp only [planes, Nat.cast_zero, neg_zero, feed_zero G H _ _ hu, mixed, bn_smul,
    inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0), bn_total]

variable {δ : ℂ}

lemma planes_before (hu : Regular H.Trow)
    (hc : ∀ k, H.ChargeGate (W.action (S.V.T k)) (S.V.T k) δ)
    (hx : x ∈ HL (Set.Iic 0)) {i j : ℕ} (hi : i ≤ j) :
    ⟪x,Sh i (planes S R W G H j)⟫_ℂ = δ^i * ⟪x,planes S R W G H (j-i)⟫_ℂ := by
  rw [planes,planes,map_sum,inner_sum,inner_sum,Finset.mul_sum]
  exact sum_congr rfl fun k _ => delayed_before G H _ _ hu (hc k) hx hi

lemma planes_after (hu : Regular H.Trow)
    (hc : ∀ k, H.ChargeGate (W.action (S.V.T k)) (S.V.T k) δ)
    (hx : x ∈ HL (Set.Iic 0)) (i j : ℕ) :
    ⟪x,Sh ((j+i:ℕ):ℤ) (planes S R W G H j)⟫_ℂ =
      δ^j * (2:ℂ)⁻¹ * ⟪x,(directed G H).bn (mixed S R W) i⟫_ℂ := by
  rw [planes,map_sum,inner_sum]
  simp_rw [delayed_after G H _ _ hu (hc _) hx,← Finset.mul_sum,← inner_sum,bn_total]
  rw [mixed,bn_smul,inner_smul_right,mul_assoc,inv_mul_cancel_left₀ (two_ne_zero : (2:ℂ) ≠ 0)]

end Kpz.ModeExclusion.Quantum
