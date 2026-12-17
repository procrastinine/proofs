import Kpz.ThermalCells.WeightedBands

/-!
# The susceptibility and the spectrum in physical units

Cell currents and physical currents are normalized with their own
susceptibilities. The factor from the direct sum cancels the change
of susceptibility exactly.
-/

noncomputable section

open MeasureTheory
open Finset Filter Kpz.Setting
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

open scoped ENNReal


variable (E) {a : Fin m → H}

theorem induced_measure (ha : ∀ i, a i ∈ E.core) (k : ℝ) :
    (E.induced m).μ (averaged a) k =
      ENNReal.ofReal (m:ℝ)⁻¹ • E.μ (∑ i, ph k i.val • a i) (m*k) := by
  have : IsFiniteMeasure
      (ENNReal.ofReal (m:ℝ)⁻¹ • E.μ (∑ i, ph k i.val • a i) (m*k)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h := E.averaged_mem ha
  have hu : (∑ i, ph k i.val • a i) ∈ E.core :=
    E.core.sum_mem fun i _ => E.core.smul_mem _ (ha i)
  have he : amplitude (averaged a) k = weight m • (∑ i, ph k i.val • a i) := by
    unfold amplitude winding
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [averaged_apply, smul_comm]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [(E.induced m).transform h,E.induced_phi h h,he,E.phi_normalize,
    Fibre.charFun_smul',ENNReal.toReal_ofReal (by positivity),E.transform hu,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]

theorem induced_band (ha : ∀ i, a i ∈ E.core) (k w : ℝ) :
    (E.induced m).band (averaged a) k w =
      (m:ℝ)⁻¹ * E.band (∑ i, ph k i.val • a i) (m*k) w := by
  rw [band,band,E.induced_measure ha,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity)]

variable {E}

lemma current_band (A : Charge E) (k w : ℝ) :
    A.spectrum.currentMass k w = A.correlation.χ⁻¹ * E.band A.j k w := by
  change (ENNReal.ofReal A.correlation.χ⁻¹ • E.μ A.j k).real (Set.Icc (-w) w) = _
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (inv_nonneg.mpr A.correlation.χ_pos.le)]
  rfl

namespace Balance
variable (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)

include ha in
theorem band_identity (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)
    (k w : ℝ) :
    (B.charge hp).spectrum.currentMass k w = A.correlation.χ⁻¹ * E.band (B.cutSum k) (m*k) w := by
  have hA : A.correlation.χ = (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re := by
    rw [A.susceptibility,E.static_sum A.spin,ha]
  rw [current_band,B.susceptibility,← hA]
  change _ * (E.induced m).band (averaged B.cut) k w = _
  rw [E.induced_band B.cut_mem,cutSum]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hχ := A.correlation.χ_pos
  field_simp

end Balance
end Kpz.ThermalTransport.Equilibrium
