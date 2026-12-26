import Kpz.Experiment.CountingLimit
import Kpz.Experiment.CountingMoments
import Kpz.TraceState.LawLimit

/-! Weak convergence of the projective transfer measurement on the infinite chain. -/
noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Topology ENNReal InnerProductSpace
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Probability measure for the two projective measurements in the finite open interval. -/
def finiteTransferProb (hH : qᴴ=q) (n : ℕ) (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨finiteTransferLaw hH n t,finiteTransferLaw_prob hH n t⟩

theorem transfer_law_exists (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (fun n => finiteTransferProb hH n t) atTop (𝓝 ν) := by
  refine TraceState.exists_limit_of_charFun (fun n => integrable_finiteTransferLaw hH t n _)
    (finiteTransferLaw_second_limit hH h0 htr t).bddAbove_range fun u => ?_
  obtain ⟨W,hW⟩ := countingCocycle_tendsto hH u ht
  let idv := emb (d:=d) 0 1 1
  have htrace : ∀ᶠ n : ℕ in atTop, charFun (finiteTransferProb hH n t : Measure ℝ) u =
      ⟪idv,emb (1-(n:ℤ)) (2*n) (countingCocycle q n u t)⟫_ℂ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : n-1+1 ≤ 2*n := by omega
    have h := emb_padL (d:=d) (L:=2*n) (r:=1) (o:=n-1) hl (1-(n:ℤ)) (1 : Matrix (Cfg d 1) (Cfg d 1) ℂ)
    rw [pad_identity hl,show 1-(n:ℤ)+((n-1:ℕ):ℤ)=0 by omega] at h
    change charFun (chargeLaw (leftCharge_hermitian hH n) (spinUnitary d (2*n) (-t))) u = _
    rw [countingCocycle_charFun hH,show idv = _ from h.symm,inner_emb]
    simp [div_eq_mul_inv,mul_comm]
  exact ⟨_,((tendsto_const_nhds (x:=idv)).inner hW).congr' (htrace.mono fun _ e => e.symm)⟩

/-- The infinite-chain transfer law is the unique weak limit of the finite Born laws. -/
def transferLaw (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    ProbabilityMeasure ℝ := (transfer_law_exists hH h0 htr ht).choose

theorem finiteTransfer_tendsto (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => finiteTransferProb hH n t) atTop (𝓝 (transferLaw hH h0 htr t ht)) :=
  (transfer_law_exists hH h0 htr ht).choose_spec

end Kpz.Experiment
