import Kpz.Experiment.CountingLimit
import Kpz.Experiment.CountingMoments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyConvergence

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

/-- Uniform second moments imply tightness on the real transfer axis. -/
theorem tight_of_second {μ : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ n, Integrable (fun j : ℝ => j^2) (μ n : Measure ℝ))
    (hb : BddAbove (range (fun n => ∫ j : ℝ, j^2 ∂(μ n : Measure ℝ)))) :
    IsTightMeasureSet (range fun n => (μ n : Measure ℝ)) := by
  obtain ⟨M,hM⟩ := hb
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => he ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' he
  let R := max 1 (M/ε.toReal)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfac : M ≤ ε.toReal * R := by
    rw [mul_comm]; exact (div_le_iff₀ hp).1 (le_max_right _ _)
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨n,rfl⟩
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun j : ℝ => sq_nonneg j) (hi n) R
  have hs : (Icc (-R) R)ᶜ ⊆ {j : ℝ | R ≤ j^2} := by
    intro j hj
    have h : R < |j| := by
      by_contra! h
      exact hj (abs_le.mp h)
    have hh := le_self_pow₀ (hR.trans h.le) (by decide : 2 ≠ 0)
    change R ≤ j^2
    simpa only [sq_abs] using h.le.trans hh
  have hm' := (measureReal_mono (μ := (μ n : Measure ℝ)) hs).trans ((le_div_iff₀ hR0).2 (by
    have := hm.trans (hM (mem_range_self n)); nlinarith : _ ≤ M))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
  exact hm'.trans ((div_le_iff₀ hR0).2 hfac)

theorem transfer_law_exists (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (fun n => finiteTransferProb hH n t) atTop (𝓝 ν) := by
  let μ := fun n => finiteTransferProb hH n t
  have hcompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have eq : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ range μ} = range (fun n => (μ n : Measure ℝ)) := by
      ext z; constructor
      · rintro ⟨a,⟨n,rfl⟩,rfl⟩; exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩
    rw [eq]
    exact tight_of_second (fun n => integrable_finiteTransferLaw hH t n _) (finiteTransferLaw_second_limit hH h0 htr t).bddAbove_range
  obtain ⟨ν,_,j,hj,hν⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,ProbabilityMeasure.tendsto_of_tendsto_charFun (fun u => ?_)⟩
  obtain ⟨W,hW⟩ := countingCocycle_tendsto hH u ht
  let idv := emb (d:=d) 0 1 1
  have htrace : ∀ᶠ n : ℕ in atTop, charFun (μ n : Measure ℝ) u =
      ⟪idv,emb (1-(n:ℤ)) (2*n) (countingCocycle q n u t)⟫_ℂ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : n-1+1 ≤ 2*n := by omega
    have h := emb_padL (d:=d) (L:=2*n) (r:=1) (o:=n-1) hl (1-(n:ℤ)) (1 : Matrix (Cfg d 1) (Cfg d 1) ℂ)
    rw [pad_identity hl,show 1-(n:ℤ)+((n-1:ℕ):ℤ)=0 by omega] at h
    change charFun (chargeLaw (leftCharge_hermitian hH n) (spinUnitary d (2*n) (-t))) u = _
    rw [countingCocycle_charFun hH,show idv = _ from h.symm,inner_emb]
    simp [div_eq_mul_inv,mul_comm]
  have H : Tendsto (fun n => charFun (μ n : Measure ℝ) u) atTop (𝓝 ⟪idv,W⟫_ℂ) :=
    ((tendsto_const_nhds (x:=idv)).inner hW).congr' (htrace.mono fun _ e => e.symm)
  have hsub := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν u
  have eq := tendsto_nhds_unique (H.comp hj.tendsto_atTop) hsub
  simpa only [eq] using H

/-- The infinite-chain transfer law is the unique weak limit of the finite Born laws. -/
def transferLaw (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    ProbabilityMeasure ℝ := (transfer_law_exists hH h0 htr ht).choose

theorem finiteTransfer_tendsto (hH : qᴴ=q) (h0 : q≠0) (htr : trace q=0) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => finiteTransferProb hH n t) atTop (𝓝 (transferLaw hH h0 htr t ht)) :=
  (transfer_law_exists hH h0 htr ht).choose_spec

end Kpz.Experiment
