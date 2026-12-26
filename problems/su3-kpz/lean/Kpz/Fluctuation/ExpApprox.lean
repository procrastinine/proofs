import Kpz.Fluctuation.RowBlocks
import Kpz.Fluctuation.ReachNoise

/-!
# Exponentials of bounded measurements

A single truncation of the exponential series works at all matrix
sizes when the generator has bounded operator norm. This lets us
pass from observations of linear fields to their exponentials.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open NormedSpace

variable {F : Window d L}

omit [NeZero d] in
lemma Basic.pow (h : Basic F) (m : ℕ) : Basic (fun N => F N^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .one
  | succ m ih => simp only [pow_succ]; exact ih.mul h

omit [NeZero d] in
lemma exp_tail {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneClass E]
    {A : E} {b : ℝ} (ha : ‖A‖ ≤ b) (p : ℕ) :
    ‖exp A - ∑ j ∈ range p, ((j.factorial : ℂ)⁻¹) • A^j‖ ≤
    ∑' j : ℕ, ‖((((j+p).factorial:ℂ)⁻¹)) • (b:ℂ)^(j+p)‖ := by
  have hs := norm_expSeries_summable' (𝕂:=ℂ) A
  have hb := norm_expSeries_summable' (𝕂:=ℂ) (b:ℂ)
  simp only [exp_eq_tsum ℂ]
  rw [← hs.of_norm.sum_add_tsum_nat_add p,add_sub_cancel_left]
  have hs' := (summable_nat_add_iff p).mpr hs
  refine (norm_tsum_le_tsum_norm hs').trans
    (hs'.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff p).mpr hb))
  rw [norm_smul,norm_smul,norm_pow (b:ℂ),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((norm_nonneg _).trans ha)]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) ha _)) (norm_nonneg _)

lemma Basic.exp (h : Basic F) : Reach (fun N => exp (F N)) := by
  obtain ⟨b,hb,hB⟩ := h.controlled
  refine Reach.close fun ε hε => ?_
  let err := fun j : ℕ => ‖(j.factorial:ℂ)⁻¹ • (b:ℂ)^j‖
  obtain ⟨p,hp⟩ := ((tendsto_sum_nat_add err).eventually (gt_mem_nhds hε)).exists
  refine ⟨_,reach_sum (range p) (fun j _ => ((h.pow j).smul (j.factorial:ℂ)⁻¹).reach),?_⟩
  filter_upwards [hB] with N hN
  exact (size_op _).trans_lt ((exp_tail hN p).trans_lt hp)

lemma Basic.expI (h : Basic F) (t : ℝ) : Reach (fun N => expI (F N) t) := by
  simp only [Kpz.Singlet.expI,← Complex.coe_smul]
  exact ((h.smul Complex.I).smul (t:ℂ)).exp

end Kpz.Fluctuation
