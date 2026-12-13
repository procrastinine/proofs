module

public import Kpz.Profile.WaveSquareDirection
public import Kpz.Profile.WaveSquareCompression

/-!
# Mean square on one input direction

The adjoint reflected across the real spectral axis is the inverse
loop. The expected squared length is therefore a value of the
two-variable kernel in the smaller annulus. Testing the commutator
on pairs of arcs makes this bound uniform in the dimension.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K Z : Op H}
  {m : ℕ} {L l : ℝ} {W : ℂ → Ω → Operator m}

def angularMean (ν : Measure Ω) (W : ℂ → Ω → Operator m) (p : ℂ × ℂ) :=
  kernelMean ν W (spectral 1 p.1,spectral 1 p.2)

def lengthOn (W : ℂ → Ω → Operator m) (z : ℂ) (ω : Ω) := direction (W (spectral 1 z) ω)

structure Observation (ν : Measure Ω) (W : ℂ → Ω → Operator m)
    (l : ℝ) (K Z : Op H) : Prop where
  law : Law ν W l
  inverse : ∀ z : ℂ, ∀ᵐ ω ∂ν, (W (spectral 1 z) ω)⁻¹ * W (spectral 1 z) ω = 1
  reality : ∀ z : ℂ, ∀ᵐ ω ∂ν, (W (spectral 1 (-conj z)) ω)⁻¹ = star (W (spectral 1 z) ω)
  analytic : Differentiable ℂ (angularMean ν W)
  compression : Angular.Compression (angularMean ν W) K Z
  measurable : ∀ z, AEStronglyMeasurable (lengthOn W z) ν

namespace Observation

theorem diagonal (h : Observation ν W l K Z) (hm : 0 < m) (z : ℂ) :
    ∀ᵐ ω ∂ν, normalized ((W (spectral 1 z) ω)⁻¹ * W (spectral 1 z) ω) -
      angularMean ν W (z,z) = 0 := by
  have he : normalized (1 : Operator m) = 1 := by
    rw [normalized,Matrix.trace_one,Fintype.card_fin,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hi : angularMean ν W (z,z) = 1 := by
    unfold angularMean kernelMean
    have hc := integral_congr_ae ((h.inverse z).mono fun ω hw =>
      (congrArg normalized hw).trans he)
    simpa using hc
  filter_upwards [h.inverse z] with ω hw
  rw [hw,he,hi,sub_self]

variable (h : Observation ν W l K Z) (hL : 10^27 ≤ L) (hm : L^9 ≤ m)
  (hl : 0 ≤ l) (hl' : l ≤ L)

include h hL hm hl hl'

theorem strip : Angular.Strip (angularMean ν W) L :=
  ⟨h.analytic,fun _ _ hz hw => h.law.annulus_pair hL hm hl hl' hz hw⟩

theorem moment {z : ℂ} (hz : |z.im| ≤ thickness L) :
    High ν L (extreme ∘ W (spectral 1 z)) := by
  obtain ⟨_,_,hr,hs⟩ := Angular.arc_size hL
  obtain ⟨hd,ha⟩ := annulus hL hl hl' (hz.trans (hs.trans hr))
  exact h.law.high hL hm hl (spectral_ne _ _) hd ha

theorem second (hk : ‖K‖ ≤ 2) (hu : ‖Z‖ ≤ 1) {z : ℂ} (hz : |z.im| ≤ thickness L) :
    Integrable (lengthOn W z) ν ∧ (∫ ω, lengthOn W z ω ∂ν) ≤ 10^4 * L * log L := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hpm : 0 < m := by exact_mod_cast (pow_pos hp _).trans_le hm
  obtain ⟨_,_,hr,hs⟩ := Angular.arc_size hL
  have hi : Integrable (lengthOn W z) ν := by
    have ha := (annulus hL hl hl' (hz.trans (hs.trans hr))).2
    have hb : 10^18 * (ranks l (spectral 1 z):ℝ)^2 ≤ m :=
      le_trans (by gcongr) (length_large hL hm).1
    refine (h.law.second hl (spectral_ne _ _) hb).1.mono' (h.measurable z) ?_
    filter_upwards with ω
    rw [lengthOn,Real.norm_eq_abs,abs_of_nonneg (direction_nonneg _)]
    exact direction_bound _ hpm
  have he : (↑(∫ ω, lengthOn W z ω ∂ν):ℂ) = angularMean ν W (-conj z,z) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [h.reality z] with ω hw
    simp only [lengthOn,direction_eq,hw]
  refine ⟨hi,?_⟩
  have he' := (h.strip hL hm hl hl').narrow_bound hL h.compression hk hu
    (z:=-conj z) (by simpa using hz) hz
  rw [← he,Complex.norm_real] at he'
  exact (le_norm_self _).trans he'

end Observation

end Kpz.Profile.UniformColour.Certificate.Square
