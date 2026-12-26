import Kpz.Fluctuation.BlockLaw

/-!
# A scalar test for independent growth modes

The lower bound from the chain passes to a fourth cumulant of the
limiting field. On the comparison side the unit-time hypotheses specify
which properties of the stationary growth processes are used.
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

variable {a : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Process Ω} {α : ι → ℝ}

theorem exchange_field_lower (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d)
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    LowerGrid (exchangeFloor d a) (sumTest
      (statistic (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)))) := by
  intro b hb
  filter_upwards [exchange_cumulant ha₁ ha hh ht hn hb] with T hT
  filter_upwards [hT] with M hM
  exact ge_of_tendsto ((field_cumulants hd hh ht hn).lag T M) hM

theorem scalar_test (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    LowerGrid (exchangeFloor d (d/2)) (sumTest
      (statistic (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)))) :=
  exchange_field_lower hd (by omega) (by omega) hh ht hn

theorem field_exclusion [Countable ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hs : Summable fun i => α i^2)
    (hy : ∀ i, GrowthMode μ (Y i)) :
    ¬ IndependentSum μ Y α (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)) :=
  sum_excludes (scalar_test hd hh ht hn) (exchangeFloor_pos (by omega) (by omega)) hs hy

theorem field_exclusion_kpz [Countable ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hs : Summable fun i => α i^2)
    {k : ι → ModeExclusion.Kernel} {L w : ι → ℝ} (hL : ∀ i, 0 < L i)
    (h : ∀ i, Stationary μ (Y i) 1) (hg : ∀ i, GaussianSnapshot μ (Y i))
    (hc : ∀ i, HeightControl μ (Y i)) (hu : ∀ i, UnitLaw (k i))
    (hp : ∀ i, ∀ t, 0 < t → ∀ x y : ℝ, quadratic μ (Y i) t x y =
      k i (L i*t^(2/3:ℝ))⁻¹ ((x-y-w i*t)*(L i*t^(2/3:ℝ))⁻¹)) :
    ¬ IndependentSum μ Y α (fieldLaw d) (ModeExclusion.change (exchangeProcess hd ht)) :=
  field_exclusion hd hh ht hn hs
    (fun i => growth_of_kpz (w i) (hL i) (h i) (hg i) (hc i) (hu i) (hp i))

theorem field_exclusion_finite [Fintype ι] (hd : 2 ≤ d) (hh : qᴴ = q)
    (ht : trace q = 0) (hn : chi q = 1) (hy : ∀ i, GrowthMode μ (Y i))
    (hi : ∀ t x : ℝ, 0 < t → ProbabilityTheory.iIndepFun
      (fun i => ModeExclusion.change (Y i) t x) μ) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → ProbabilityTheory.IdentDistrib (modeSum α Y t x univ)
      (ModeExclusion.change (exchangeProcess hd ht) t x) μ (fieldLaw d) :=
  sum_excludes_finite (scalar_test hd hh ht hn) (exchangeFloor_pos (by omega) (by omega))
    hy hi α

end Kpz.Fluctuation
