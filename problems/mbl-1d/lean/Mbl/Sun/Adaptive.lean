module

public import Mbl.Sun.Persistence

/-!
# A general memory theorem for successive spin additions

This statement groups the estimates on one probability space.
The second assertion is convergence on compact time intervals under
a summability assumption on root mean square couplings. The supremum
in the memory estimate is always over the entire time axis.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
    {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {N ρ : ℝ}

theorem adaptive_memory {B w v : ℕ → ℝ} {K : ℝ}
    (hN : (Fintype.card ι : ℝ) ≤ N)
    (hν : ∀ j, BoundedDensity (ν j) ρ) (hb : C.Moments ν B)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    (hv : ∀ j, 0 < v j) (hs : Summable v) (hK : 0 ≤ K)
    (hc : ∀ j, Path.rate N ρ B w j ≤ K * (v j)^2) :
    Integrable C.loss (Measure.infinitePi ν) ∧
    (∀ ω, C.loss ω = ⨆ n, ⨆ t, 1 - C.amplitude n ω t) ∧
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤ 2 * K * (∑' j, v j)^2 ∧
    (Summable (fun n => Real.sqrt (B (n+1))) →
      ∀ᵐ ω ∂Measure.infinitePi ν,
        (∀ T, TendstoUniformlyOn (fun n => C.amplitude n ω) (C.limit ω)
          atTop (Set.Icc (-T) T)) ∧ Continuous (C.limit ω) ∧
        ∀ t, 1 - C.limit ω t ≤ C.loss ω) := by
  refine ⟨C.integrable_loss _, C.loss_eq, C.memory_sum hN hν hb hw hl hv hs hK hc,
    fun h => ?_⟩
  filter_upwards [C.summable_ae hb h] with ω hw'
  exact ⟨C.uniform_limit hw', C.limit_continuous hw', C.limit_deficit hw'⟩

/-- At the critical exponential rate a nonincreasing factor with
summable square root suffices for a vanishing memory deficit in the tail. -/
theorem critical_factor {b : ℕ} {G : ℝ} {u : ℕ → ℝ}
    (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ) (hG : 0 ≤ G)
    (hu : ∀ j, 0 < u j) (hl : ∀ j, u (j+1) ≤ u j)
    (hs : Summable (fun j => Real.sqrt (u j)))
    (hb : C.Moments ν (fun j => G * ((2:ℝ)^(b+(j+1)))⁻¹ * (u j)^2)) :
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤
      8 * ρ * (Real.pi * G + 1) * (∑' j, Real.sqrt (u j))^2 := by
  let w (j : ℕ) := ((2:ℝ)^(b+(j+1)))⁻¹ * u j
  have hw (j : ℕ) : 0 < w j := by unfold w; exact mul_pos (by positivity) (hu j)
  have hx (j : ℕ) : w (j+1) ≤ w j := by
    exact mul_le_mul (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) (hl j)
      (hu _).le (by positivity)
  have hr := (hν 0).1
  have hk : 0 ≤ 4 * ρ * (Real.pi * G + 1) := by positivity
  refine (C.memory_sum hN hν hb hw hx (fun j => Real.sqrt_pos.mpr (hu j)) hs hk
    (fun j => ?_)).trans_eq (by ring)
  unfold Path.rate w
  rw [Real.sq_sqrt (hu j).le, ← pow_add]
  have h := hu j
  apply le_of_eq
  field_simp

end Mbl.Sun.Sequence.Chain
