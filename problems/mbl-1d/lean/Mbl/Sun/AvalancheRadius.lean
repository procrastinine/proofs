module

public import Mbl.Sun.AvalancheBound

/-!
# Dependence on the size of the original inclusion

For a bath of at most b spins and coupling decay exp(−r/ξ), the
radius sufficient for a prescribed tolerance grows at most linearly
in b. This is an upper bound on the size of the affected region.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open MeasureTheory

lemma log_ratio (s : ℕ) (ξ : ℝ) :
    Real.log (ratio s (Real.exp (-ξ⁻¹))) = (s:ℝ)/2 * Real.log 2 - ξ⁻¹ := by
  unfold ratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_exp]
  ring

namespace Process.Controls

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Process Ω ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b s R : ℕ} {ρ g ξ δ : ℝ}

theorem radius (h : P.Controls μ (fun _ => ρ) (strength s g (Real.exp (-ξ⁻¹))))
    (hD : (Fintype.card ι : ℝ) ≤ 2^b) (hs : 0 < s) (hg : 0 < g) (hδ : 0 < δ)
    (hξ : (s:ℝ)/2 * Real.log 2 < ξ⁻¹)
    (hR : ((b:ℝ)/2 * Real.log 2 +
        Real.log (prefactor s ρ (ratio s (Real.exp (-ξ⁻¹))) * g / δ)) /
        (ξ⁻¹ - (s:ℝ)/2 * Real.log 2) ≤ (R:ℝ) + 1) :
    (∫ x, P.loss (s*R) x ∂μ) ≤ δ := by
  let q := ratio s (Real.exp (-ξ⁻¹))
  let K := prefactor s ρ q * g
  have hp : 0 < q := ratio_pos s (Real.exp_pos _)
  have hq : q < 1 := by
    rw [← Real.log_lt_log_iff hp one_pos, Real.log_one]
    exact (log_ratio s ξ).trans_lt (sub_neg.mpr hξ)
  refine (h.shells hD hs hg (Real.exp_pos _) hq R).trans ?_
  change K * Real.sqrt ((2:ℝ)^b) * q^(R+1) ≤ δ
  by_cases hk : K ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk
      (Real.sqrt_nonneg _)) (by positivity)).trans hδ.le
  have hpos := lt_of_not_ge hk
  change ((b:ℝ)/2 * Real.log 2 + Real.log (K / δ)) /
    (ξ⁻¹ - (s:ℝ)/2 * Real.log 2) ≤ (R:ℝ)+1 at hR
  rw [div_le_iff₀ (sub_pos.mpr hξ), Real.log_div hpos.ne' hδ.ne'] at hR
  rw [← Real.log_le_log_iff (by positivity) hδ, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hpos.ne' (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
    Real.log_pow, Nat.cast_add, Nat.cast_one, show Real.log q = _ from log_ratio s ξ]
  linarith only [hR]

end Process.Controls

end Mbl.Sun.Avalanche
