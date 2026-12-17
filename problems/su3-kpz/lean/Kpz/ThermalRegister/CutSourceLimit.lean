import Kpz.ThermalRegister.CutImagSource

/-!
# The thermal vector of a local imaginary-time mean

Successive approximations differ by a local matrix whose operator
norm is smaller than every geometric rate in the smaller radius.
Hence they define a common vector in the thermal representation
with the same error bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology

variable [NeZero d] (η : Bond d) (β : ℝ) (J : Obs d 2) {w : ℝ → ℂ} {q : ℝ} {r : ℕ}

lemma source_error_at (hw : UnitWeight w) (hq : 2 ≤ q) (hr : 1 ≤ r) (hn : r ≤ n+1) :
    ‖sourceMatrix η β J w (n+1) - inBox n 0 (sourceBox η β J w r)‖ ≤
      sourcePrice η β J q * (1/q)^r := by
  rw [embed_source η β J hw hr hn]
  exact hw.difference (chainH η n) _ _ _ (fun _ ht => source_step η β J ht hq hr hn)

lemma source_support (w : ℝ → ℂ) (r : ℕ) :
    Supported (sourceBox η β J w r) r := emb_mem _ _

lemma source_step_test (hw : UnitWeight w) (hq : 2 ≤ q) (hr : 1 ≤ r) (hrs : r ≤ s) :
    Test s (sourcePrice η β J q * (1/q)^r)
      (sourceBox η β J w s - sourceBox η β J w r) := by
  refine ⟨(source_support _ _ _ _ s).sub ((source_support _ _ _ _ r).grow hrs),?_⟩
  obtain _|s := s
  · omega
  rw [map_sub,← inBox_zero (sourceBox η β J w r)]
  unfold sourceBox
  rw [boxMatrix_vector]
  exact source_error_at η β J hw hq hr hrs

end Auxiliary

namespace GibbsLimit

open Filter
open scoped Topology

variable [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)
  (J : Obs d 2) {w : ℝ → ℂ} (hw : UnitWeight w) {q : ℝ} {r : ℕ}

include hw in
lemma source_cauchy :
    CauchySeq (fun r => G.form.embed (sourceBox η β J w r)) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have ht : Tendsto (fun r : ℕ => sourcePrice η β J 2 * (1/2)^r) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (sourcePrice η β J 2)
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨r,fun s hs => ?_⟩
  rw [dist_eq_norm,← map_sub]
  exact ((source_step_test η β J hw le_rfl hr hs).thermal G).trans_lt he

def sourceLimit := (cauchySeq_tendsto_of_complete (G.source_cauchy J hw)).choose

lemma source_limit :
    Tendsto (fun r => G.form.embed (sourceBox η β J w r)) atTop (𝓝 (G.sourceLimit J hw)) :=
  (cauchySeq_tendsto_of_complete (G.source_cauchy J hw)).choose_spec

lemma source_error (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ‖G.form.embed (sourceBox η β J w r) - G.sourceLimit J hw‖ ≤
      sourcePrice η β J q * (1/q)^r := by
  rw [norm_sub_rev]
  apply le_of_tendsto ((G.source_limit J hw).sub_const _).norm
  filter_upwards [eventually_ge_atTop r] with s hs
  rw [← map_sub]
  exact (source_step_test η β J hw hq hr hs).thermal G

def averagedCurrent (q : One d) := G.sourceLimit (η.jcur2 q) UnitWeight.one

def currentPrimitive (q : One d) := (-(β:ℂ)) • G.sourceLimit (η.jcur2 q) UnitWeight.first

end GibbsLimit
end Kpz.ThermalTransport
