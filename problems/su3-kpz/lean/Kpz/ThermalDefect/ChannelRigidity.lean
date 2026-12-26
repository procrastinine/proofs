import Kpz.ThermalDefect.Channel
import Kpz.ThermalRegister.PairRigidity

/-!
# Uniqueness of a normalized spectral channel

Continue the order relation from the real axis along a straight
segment. The segment from zero to a point off the imaginary axis, or to
a point of the closed strip, avoids all poles and zeros. A single nonzero
vector fixes the scalar.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open Kpz.ThermalRegister (Intertwines intertwines_real bilinear)
open Kpz.ThermalState.Fusion Kpz.Profile.Cut.Jet
open scoped Matrix.Norms.Operator Kronecker Topology

namespace Kpz.ThermalDefect.Channel

variable {N : ℕ} {G : LieAlg N}
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Rep G α} {B : Rep G β}
    {J I : Type*} [Fintype J] [Fintype I]
    {P : PairSpectrum A B J} {C : Coordinates J I}
    {z : ℂ}

lemma along_regular (hz : RegularPoint z) {w : ℂ} (hw : w ∈ segment ℝ (0:ℂ) z) :
    RegularPoint w := by
  obtain ⟨a,b,ha,hb₀,hab,rfl⟩ := hw
  rw [smul_zero,zero_add]
  rcases hz with hz|hz
  · by_cases hb : b = 0
    · right
      rw [hb,zero_smul]
      norm_num [Strip.inside]
    left
    rw [Complex.smul_re,smul_eq_mul]
    exact mul_ne_zero hb hz
  · right
    change |(b • z).im| ≤ 1/2
    rw [Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hb₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hz

lemma regular_analytic (P : PairSpectrum A B J) (hp : Phases C)
    (hz : RegularPoint z) : AnalyticAt ℂ (spectralGate P C) z := by
  unfold spectralGate PairSpectrum.op
  apply Finset.analyticAt_fun_sum
  exact fun j _ => (hp.regular hz j).2.smul analyticAt_const

/-- The order relation at every regular rapidity. -/
theorem spectral_exchange (h : C.Matches P) (hp : Phases C) (hz : RegularPoint z) :
    Intertwines A B z (spectralGate P C z) := by
  refine ⟨P.op_inv _,fun x => ?_⟩
  let S := segment ℝ (0:ℂ) z
  have hs : IsPreconnected S := (convex_segment (0:ℂ) z).isPreconnected
  have h₀ : ((0:ℝ):ℂ) ∈ S := by rw [Complex.ofReal_zero]; exact left_mem_segment ℝ _ _
  have h₁ : z ∈ S := right_mem_segment ℝ _ _
  have ht (w) (hw : w ∈ S) := regular_analytic P hp (along_regular hz hw)
  refine along_connected (f:=fun w => spectralGate P C w *
    (w • siteL A x + bilinear A B x))
    (g:=fun w => (w • siteL A x - bilinear A B x) * spectralGate P C w)
    hs h₀ ?_ ?_ ?_ h₁
  · exact fun w hw => (ht w hw).mul ((analyticAt_id.smul analyticAt_const).add analyticAt_const)
  · exact fun w hw => ((analyticAt_id.smul analyticAt_const).sub analyticAt_const).mul (ht w hw)
  · intro u
    exact (intertwines_real (P.gate_iff.mpr (raw_ratio h u))).2 x

theorem normalized_line [Nonempty α] [Nonempty β] (h : C.Matches P) (hp : Phases C)
    (hz : z.re ≠ 0) {W : PairM α β} (hw : Intertwines A B z W)
    {v : α × β → ℂ} (hv : v ≠ 0) {c : ℂ}
    (ht : spectralGate P C z *ᵥ v = v) (he : W *ᵥ v = c • v) :
    W = c • spectralGate P C z := by
  obtain ⟨w,rfl⟩ := (spectral_exchange h hp (Or.inl hz)).unique hw hz (hp.unit P (Or.inl hz))
  rw [Matrix.smul_mulVec,ht] at he
  rw [smul_left_injective ℂ hv he]

end Kpz.ThermalDefect.Channel
