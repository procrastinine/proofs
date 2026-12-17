import Kpz.ModeExclusion.CumulantGrid

/-!
# A fourth-cumulant comparison using only physical block measurements

A candidate needs to match the individual two-measurement cumulants
only at integer lags and integer separations. There is no assumption
that a joint space-time spin field exists.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

def MatchesCounts (q : Matrix (Fin d) (Fin d) ℂ) (F : Kernel) :=
  ∀ t : ℕ, 0 < t → ∀ i j : ℕ, Tendsto (fun N => blockCumulant q N t i j)
    atTop (𝓝 (F t ((i:ℝ)-j)))

lemma MatchesCounts.lag {F : Kernel} (hc : MatchesCounts q F) (T M : ℕ) :
    Tendsto (fun N => lagAverage (sampled q N) T M) atTop (𝓝 (sumTest F T M)) := by
  have he (t : ℕ) : Tendsto (fun N => sampled q N t M) atTop (𝓝 (spatial F t M)) := by
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · simp [sampled,spatial]
    · simp only [sampled,spatial,ite_eq_right ht.ne',cumulantGrid,grid,div_eq_inv_mul]
      exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        hc t ht i j)
  exact Tendsto.div_const
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => he (Nat.dist i j)) _

variable {a : ℕ} {F : Kernel}

theorem MatchesCounts.lower (hc : MatchesCounts q F) (ha₁ : 1 ≤ a) (ha : a < d)
    (hg : StrongLimit q G) (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1)
    (hdec : Tendsto (response G) atTop (𝓝 0)) :
    LowerGrid (exchangeFloor d a) (sumTest F) := by
  intro b hb
  filter_upwards [ordered_cumulant ha₁ ha hg hh h0 ht hn hdec hb] with T hT
  filter_upwards [hT] with M hM
  exact ge_of_tendsto (hc.lag T M) hM

variable {Ω Ψ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ψ}
    {B : Process Ψ} {Y : ι → Process Ω} {α : ι → ℝ}

theorem counts_exclusion [Countable ι] (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1)
    (hdec : Tendsto (response G) atTop (𝓝 0)) (hs : Summable fun i => α i^2)
    (hy : ∀ i, GrowthMode μ (Y i)) (hi : IndependentSum μ Y α ν B) :
    ¬ MatchesCounts q (statistic ν B) := by
  intro hc
  have ha : 1 < d := hd
  exact (hc.lower le_rfl ha hg hh h0 ht hn hdec).not_upper (exchangeFloor_pos le_rfl ha)
    (hi.nonpositive hs (fun i => (hy i).stationary) (fun i => (hy i).upper))

end Kpz.ModeExclusion.Microscopic
