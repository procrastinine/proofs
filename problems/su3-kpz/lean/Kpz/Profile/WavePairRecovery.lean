import Kpz.Profile.WaveLagGram
import Kpz.Profile.WaveAngleLag
import Kpz.Profile.ScatterPairedGap

/-!
# Recovery of the paired auxiliary charge in the open strip

The paired gate acts by a unimodular multiplier on the charge.
Together with decay of the averaged channel this gives norm
preservation for the transported auxiliary charge. In particular,
the mixed trace calculation for a local exchange has no error term
throughout the open strip.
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


open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {a s : ℕ} (R : RectangleModule ι d a s)

theorem paired_relaxation (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (u t : ℝ) (ht : |t| ≤ 1) (htq : trace q = 0) :
    Tendsto (fun l => normalizedHS
      ((averageChannel (R.pairedAsGate ha₀ ha hs u t ht))^[l] (R.pairCharge q))) atTop (𝓝 0) := by
  obtain ⟨C,c,_,hc,h⟩ := paired_gap d
  refine squeeze_zero (fun _ => normalizedHS_nonneg _) (h ι a s R ha₀ ha hs u t ht q htq) ?_
  have hu : 0 < ((s:ℝ)+|u|)^2 := by positivity
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).atTop_div_const hu))
  simpa only [Function.comp_def,neg_div,neg_mul,mul_zero] using he.const_mul (C * s * ‖q‖)

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation) [IsMarkovKernel κ]

include A in
theorem paired_isometric (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| < 1) :
    ‖pairedRows i u t ht.le (qv Q 0)‖ = ‖qv Q 0‖ := by
  obtain ⟨hp,hv⟩ := A.paired_charge hJ hq i u t ht
  have he := J.coefficient_charge
  have hx : ev q ∈ J.spectrum.space := by rw [J.normalized]; exact J.spectrum.charge
  have h : ∀ᵐ p ∂brillouin ⊗ₘ κ,
      ‖J.spectrum.coefficient (pairedRows i u t ht.le (ev q)) p‖ =
        ‖J.spectrum.coefficient (ev q) p‖ := by
    filter_upwards [hv,he] with p hv' he'
    rw [hv',he',norm_one]
    exact A.pairPhase_norm p i u ht
  have hn : ‖J.spectrum.coefficient (pairedRows i u t ht.le (ev q))‖ =
      ‖J.spectrum.coefficient (ev q)‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ h' => h'.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ h' => h'.ge))
  rw [J.spectrum.coefficient_of_mem hp,J.spectrum.coefficient_of_mem hx,
    J.spectrum.transform.norm_map,J.spectrum.transform.norm_map] at hn
  rw [← J.normalized]
  exact hn

include A in
theorem pairedCut_norm (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| < 1) :
    ‖pairedCut Q i u t ht.le‖ =
      normalizedHS ((exteriorRectangle (row_height i) (i.2+1)).pairCharge Q) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  let G := R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht.le
  exact norm_bn_exact (G := G) (Q := R.pairCharge Q) (q := Q)
    (R.pairCharge_commute Q u t) J.hermitian J.traceless
    (R.pairCharge_adjoint J.hermitian) (R.pairCharge_trace (row_height i) J.traceless)
    (A.paired_isometric hJ hq i u t ht)
    (paired_relaxation R (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht.le J.traceless)

end Continuation
end JointRows
end Kpz.Profile.Cut
