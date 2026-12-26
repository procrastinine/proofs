import Kpz.Fluctuation.FieldExclusion
import Kpz.ModeExclusion.KPZSlope

/-!
# The exchange field and stationary KPZ slopes

The exchange field has centered increments, so an independent
Gaussian summand with a nonzero mean cannot change the conclusion.
We compare only the laws of individual differences at integer lags
and displacements. This also gives an exclusion using separate pairs
of measurements with no joint convergence hypothesis.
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

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory Kpz.ModeExclusion Kpz.ModeExclusion.Counting Kpz.ModeExclusion.Microscopic
open Kpz.ModeExclusion.Microscopic.Interval Kpz.Yangian.Periodic

open ProbabilityTheory

variable {Ω Ψ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Y : ι → Process Ω} {α : ι → ℝ} {V : Process Ψ} {c : ℝ → ℝ → ℝ}

lemma reading_integrable (v : Space d) : Integrable (reading v) (fieldLaw d) :=
  ((Lp.memLp (random d v)).integrable (by norm_num)).re

lemma exchange_mean (hd : 2 ≤ d) (ht : trace q = 0) (t x : ℝ) :
    ∫ ω, exchangeProcess hd ht t x ω ∂fieldLaw d = (⟪unitVec d,unitBlock ht⟫_ℂ).re := by
  obtain ⟨V,hV,he⟩ := shift_action (d := d) ⟨_,offset_limit x⟩
  have hu := V.inner_map_map (unitVec d) (unitBlock ht)
  rw [hV.fixed,he] at hu
  have hf := (flow hd t).inner_map_map (unitVec d) (translation d x (unitBlock ht))
  rw [(flow_substitutes hd t).fixed] at hf
  rw [exchangeProcess,reading_mean,fieldBlock,hf,translation,hu]

lemma exchange_change_mean (hd : 2 ≤ d) (ht : trace q = 0) (t x : ℝ) :
    ∫ ω, ModeExclusion.change (exchangeProcess hd ht) t x ω ∂fieldLaw d = 0 := by
  unfold ModeExclusion.change
  simp only [Pi.sub_apply]
  rw [integral_sub (show Integrable (exchangeProcess hd ht t x) (fieldLaw d) from reading_integrable _)
    (show Integrable (exchangeProcess hd ht 0 0) (fieldLaw d) from reading_integrable _),exchange_mean,
    exchange_mean,sub_self]

lemma difference_integrable (hd : 2 ≤ d) (ht : trace q = 0) (t x : ℝ) :
    Integrable (ModeExclusion.change (exchangeProcess hd ht) t x) (fieldLaw d) :=
  (reading_integrable _).sub (reading_integrable _)

omit [IsProbabilityMeasure ν] in
lemma comparison_cumulant [Countable ι] (hd : 2 ≤ d) (ht : trace q = 0)
    (hs : Summable fun i => α i^2) (hy : ∀ i, KPZSlope μ (Y i))
    (hi : IndependentSum μ Y α ν (fun t x ω => V t x ω - c t x))
    (t x : ℝ) (hp : 0 < t)
    (he : IdentDistrib (ModeExclusion.change (exchangeProcess hd ht) t x) (V t x)
      (fieldLaw d) ν) :
    statistic (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)) t x =
      statistic ν (fun t x ω => V t x ω - c t x) t x := by
  have hl := he.comp (u := fun v : ℝ => v - c t x) (by fun_prop)
  have hm := hi.mean hs (fun i => (hy i).stationary) t x hp
  have hz := hl.integral_eq.trans hm
  simp only [Function.comp_apply] at hz
  rw [integral_sub (difference_integrable hd ht t x) (integrable_const _),
    exchange_change_mean,integral_const,probReal_univ,one_smul,zero_sub,neg_eq_zero] at hz
  simp only [statistic,hz,sub_zero]
  exact same_cumulant he


omit [IsProbabilityMeasure ν] in
theorem kpz_separation [Countable ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hs : Summable fun i => α i^2)
    (hy : ∀ i, KPZSlope μ (Y i))
    (hi : IndependentSum μ Y α ν (fun t x ω => V t x ω - c t x)) :
    ∃ t : ℕ, 0 < t ∧ ∃ i j : ℕ, ¬ IdentDistrib
      (ModeExclusion.change (exchangeProcess hd ht) t ((i:ℝ)-j))
      (V t ((i:ℝ)-j)) (fieldLaw d) ν := by
  by_contra! h
  have he : spatial (statistic (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht))) =
      spatial (statistic ν (fun t x ω => V t x ω - c t x)) := by
    funext t N
    rcases Nat.eq_zero_or_pos t with rfl|hp
    · simp [spatial]
    simp only [spatial,ite_eq_right hp.ne',grid]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact comparison_cumulant (V:=V) (c:=c) hd ht hs hy hi _ _ (by exact_mod_cast hp)
      (h t hp i j)
  have hu := hi.kpz_upper hs hy
  rw [sumTest,← he] at hu
  exact (scalar_test hd hh ht hn).not_upper (exchangeFloor_pos (by omega) (by omega)) hu

theorem no_kpz_sum [Countable ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hs : Summable fun i => α i^2)
    (hy : ∀ i, KPZSlope μ (Y i)) (c : ℝ → ℝ → ℝ) :
    ¬ IndependentSum μ Y α (fieldLaw d)
      (fun t x ω => ModeExclusion.change (exchangeProcess hd ht) t x ω - c t x) := by
  intro hi
  obtain ⟨t,_,i,j,he⟩ := kpz_separation (c:=c)
    (V:=ModeExclusion.change (exchangeProcess hd ht)) hd hh ht hn hs hy hi
  exact he (IdentDistrib.refl (process_measurable hd ht _ _).aemeasurable)

theorem no_kpz_measurements [Countable ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hs : Summable fun i => α i^2)
    (hy : ∀ i, KPZSlope μ (Y i))
    (hi : IndependentSum μ Y α ν (fun t x ω => V t x ω - c t x)) :
    ∃ t : ℕ, 0 < t ∧ ∃ i j : ℕ, ¬Tendsto
      (fun N => readings (bulkOutcomes hh N t i j)) atTop
        (𝓝 (target ν (V t ((i:ℝ)-j)))) := by
  obtain ⟨t,hp,i,j,he⟩ := kpz_separation (c:=c) (V:=V) hd hh ht hn hs hy hi
  refine ⟨t,hp,i,j,fun hl => he ⟨(process_measurable hd ht _ _).aemeasurable,?_,?_⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,hw⟩ := hi t ((i:ℝ)-j) (by exact_mod_cast hp)
    simpa only [Pi.add_def,sub_add_cancel] using
      (hw.aemeasurable_snd.add (aemeasurable_const (b := c t ((i:ℝ)-j))))
  · exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ))
      (tendsto_nhds_unique (block_law hd hh ht t i j) hl)


end Kpz.Fluctuation
