import Kpz.Profile.WaveLag
import Kpz.Profile.WaveAngleRows
import Kpz.Profile.ScatterPairCharge

/-!
# Translation moments for the difference of two paired gates

The two auxiliary charges give a tracial vector whose discrete gradient
is the difference of the shifted rows acting on the physical charge.
Its binomial moments therefore control the chord distance on almost
every momentum fibre.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


def pairedCut (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (u t : ℝ) (ht : |t| ≤ 1) :=
  let R := exteriorRectangle (row_height i) (i.2+1)
  (R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht).bn
    (R.pairCharge q) 0

theorem pairedCut_centered (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| ≤ 1) : pairedCut q i u t ht ∈ H0 :=
  bn_centered _ ((exteriorRectangle (row_height i) (i.2+1)).pairCharge_trace (row_height i) hq) _

theorem pairedCut_gradient (q : Matrix (Fin d) (Fin d) ℂ)
    (i : RowIndex d) (u t : ℝ) (ht : |t| ≤ 1) :
    qv q 0 - pairedRows i u t ht (qv q 0) =
      pairedCut q i u t ht - Sh (-1) (pairedCut q i u t ht) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  exact gate_gradient (R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht)
    (Q := R.pairCharge q) (R.pairCharge_commute q u t)

def cutDifference (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (u x y : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :=
  pairedCut q i u x hx - pairedCut q i u y hy

theorem cutDifference_gradient (q : Matrix (Fin d) (Fin d) ℂ)
    (i : RowIndex d) (u x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    pairedRows i u y hy (qv q 0) - pairedRows i u x hx (qv q 0) =
      cutDifference q i u x y hx hy - Sh (-1) (cutDifference q i u x y hx hy) := by
  calc
    _ = (qv q 0 - pairedRows i u x hx (qv q 0)) -
        (qv q 0 - pairedRows i u y hy (qv q 0)) := by abel
    _ = _ := by
      rw [pairedCut_gradient,pairedCut_gradient,cutDifference,map_sub]
      abel

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation) [IsMarkovKernel κ]
  {ρ B : ℝ}

theorem chord_bound (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u x y : ℝ) (hx : |x| < 1) (hy : |y| < 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ l, let z := cutDifference Q i u x y hx.le hy.le
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ B / (1+ρ)^l) :
    ∀ᵐ k ∂brillouin, Dk k ^ 2 ≤ ρ →
      Integrable (fun w => ‖A.pairPhase (k,w) i u y - A.pairPhase (k,w) i u x‖^2) (κ k) ∧
      ∫ w, ‖A.pairPhase (k,w) i u y - A.pairPhase (k,w) i u x‖^2 ∂κ k ≤
        Dk k ^ 2 * (16*π*B/ρ) := by
  have hx' := A.paired_charge hJ hq i u x hx
  have hy' := A.paired_charge hJ hq i u y hy
  have he := cutDifference_gradient Q i u x y hx.le hy.le
  rw [← J.normalized] at he
  have hz : cutDifference Q i u x y hx.le hy.le ∈ H0 :=
    Submodule.sub_mem _ (pairedCut_centered J.traceless _ _ _ _)
      (pairedCut_centered J.traceless _ _ _ _)
  exact ChargeSpectrum.gradient_estimate (D := J.spectrum)
    (F := fun p => A.pairPhase p i u x) (G := fun p => A.pairPhase p i u y)
    hx'.1 hy'.1 hz he hx'.2 hy'.2 hρ hρ' (B := B) hb

theorem increment (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u x y : ℝ) (hx : |x| < 1) (hy : |y| < 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hb : ∀ l, let z := cutDifference Q i u x y hx.le hy.le
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ B * Angle.ratio x y ^ 2 / (1+ρ)^l) :
    ∀ᵐ k ∂brillouin, Dk k ^ 2 ≤ ρ →
      Angle.Increment (κ k) (fun w => A.H (k,w) i u) (Dk k ^ 2 * (16*π*B/ρ)) x y := by
  have hs := A.chord_bound hJ hq i u x y hx hy hρ hρ' (B := B * Angle.ratio x y ^ 2) hb
  filter_upwards [hs] with k hk h
  have hm := hk h
  simp only [A.chord_norm _ i u hx hy] at hm
  exact ⟨hm.1,hm.2.trans_eq (by ring)⟩

theorem lift_at (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u T : ℝ) (hT : 0 ≤ T) (hT' : T < 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ (x y : ℝ) (hx : 0 ≤ x) (h : x < y) (hy : y < 1) (l : ℕ),
      let z := cutDifference Q i u x y (by rw [abs_of_nonneg hx]; exact (h.trans hy).le)
        (by rw [abs_of_nonneg (hx.trans h.le)]; exact hy.le)
      ‖⟪z,averaged z l⟫_ℂ‖ ≤ B * Angle.ratio x y ^ 2 / (1+ρ)^l) :
    ∀ᵐ k ∂brillouin, Dk k ^ 2 ≤ ρ →
      Integrable (fun w => Angle.defect (A.H (k,w) i u T)) (κ k) ∧
      ∫ w, |Angle.defect (A.H (k,w) i u T)| ∂κ k ≤
        3 * (Dk k ^ 2 * (16*π*B/ρ)) * (-Real.log (1-T)) := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  let H := fun (k : ℝ) (w : Ω) => A.H (k,w) i u
  let K := fun k => Dk k ^ 2 * (16*π*B/ρ)
  have hs (x y : ℝ) (hx : 0 ≤ x) (h : x < y) (hy : y < 1) :
      ∀ᵐ k ∂brillouin, Dk k ^ 2 ≤ ρ → Angle.Increment (κ k) (H k) (K k) x y :=
    A.increment hJ hq i u x y ((abs_of_nonneg hx).trans_lt (h.trans hy))
      ((abs_of_nonneg (hx.trans h.le)).trans_lt hy) hρ hρ' (hb x y hx h hy)
  have ha : ∀ᵐ k ∂brillouin, ∀ n j, j ∈ Finset.range (n+1) → Dk k ^ 2 ≤ ρ →
      Angle.Increment (κ k) (H k) (K k) (Angle.mesh T n j) (Angle.mesh T n (j+1)) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
    obtain ⟨h₁,h₂,h₃⟩ := Angle.mesh_order hT hj
    exact hs _ _ h₁ h₂ (h₃.trans_lt hT')
  have hc : ∀ᵐ k ∂brillouin, ∀ n j, j ∈ Finset.range (n+1) → 0 < Angle.mesh T n j →
      Dk k ^ 2 ≤ ρ → Angle.Increment (κ k) (H k) (K k) 0 (Angle.mesh T n j) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
      ae_all_iff.mpr fun hp => ?_
    obtain ⟨_,h₂,h₃⟩ := Angle.mesh_order hT hj
    exact hs _ _ le_rfl hp (h₂.trans (h₃.trans_lt hT'))
  filter_upwards [ha,hc] with k hk hc' h
  exact Angle.lift (μ := κ k) (H := H k) (K := K k) (by unfold K; positivity) hT hT'
    ((A.measurable_H i u T).comp measurable_prodMk_left)
    (.of_forall fun w => A.continuous_H _ _ _ hT') (fun w => A.H_zero _ _ _)
    (fun n j hj hp => hc' n j hj hp h) (fun n j hj => hk n j hj h)

end Continuation
end JointRows
end Kpz.Profile.Cut
