import Kpz.ThermalCorrected.OpenCharge

/-!
# Window sizes for the finite response

The observation contains the fourth power of the buffer radius in
bonds. Choosing a fixed truncation order above fifty-seven makes the
sum of all train errors small enough for the temporal comparison.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}

open Kpz.Yangian.Corrected.Symmetric
variable {ν : ℕ → ω} {κ : ℝ}


def sampleRadius (s : ℕ) := 2 * ((s^4)^4)

structure RowSize (η : Bond d) (f : Completion S) (w L p : ℕ) (K b : ℝ) (s : ℕ) : Prop where
  disc : Ready L K b p s
  low : 4 ≤ s
  price : 17 * responsePrice η w (2*f.bound) ≤ s
  cost : 4 * Family.variationCost L K / s ≤ 1
  error : windowPrice η f L p K / (s:ℝ)^p * (s:ℝ)^57 ≤ 1
  room : (s^4)^4 + 4*(s^4+w)+4 ≤ sampleRadius s
  ceiling : edges (sampleRadius s)+1 ≤ 8*((s^4)^4)

theorem row_size (η : Bond d) (f : Completion S) (w L : ℕ) (K : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : ℕ, 58 ≤ p → ∀ᶠ s : ℕ in atTop, RowSize η f w L p K b s := by
  obtain ⟨b,hb,ht⟩ := eventually_ready L K
  refine ⟨b,hb,fun p hp => ?_⟩
  have ht' := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hu : Tendsto (fun s : ℕ => s^4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht p (by omega),eventually_ge_atTop 4,
    ht'.eventually (eventually_ge_atTop (17 * responsePrice η w (2*f.bound))),
    ht'.eventually (eventually_ge_atTop (4 * Family.variationCost L K)),
    ht'.eventually (eventually_ge_atTop (windowPrice η f L p K)),
    hu.eventually (eventually_ge_atTop (w+12))] with s hs h₀ h₁ h₂ h₃ h₄
  have h₅ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h₆ : (s^4)^2 ≤ (s^4)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hs,h₀,h₁,(div_le_one (by positivity)).mpr h₂,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
      (by rw [← pow_succ'];exact pow_le_pow_right₀ h₅ hp)
  · unfold sampleRadius
    have hh := Nat.mul_le_mul_right (s^4) (show 12 ≤ s^4 by omega)
    rw [← sq] at hh
    omega
  · unfold edges sampleRadius
    have : 0 < (s^4)^4 := by positivity
    omega

lemma RowSize.block {f : Completion S} (h : RowSize η f w L p K b s) :
    CentralBlock (centralIndex (sampleRadius s) ((s^4)^4)
      (by have := h.room;omega)) ((s^4)^4) (s^4+w) := central_block h.room

lemma RowSize.fits {f : Completion S} (h : RowSize η f w L p K b s) :
    w ≤ sampleRadius s ∧ w ≤ edges (sampleRadius s)+1 := by
  have := h.room
  unfold edges
  omega

end Kpz.ThermalTransport.FiniteRow

