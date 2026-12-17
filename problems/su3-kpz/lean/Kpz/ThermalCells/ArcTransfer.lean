import Kpz.ThermalCells.NormalizedBands
import Kpz.ThermalTransport.ArcComparison

/-!
# Transferring all three laws from cells to sites

The only identification required between a cell charge and its
components is equality of their spin sums. The comparison at small
momentum uses no information on the current at other frequencies.
-/

noncomputable section

open Finset Filter Kpz.Setting
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

namespace Balance

variable (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)
    (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)

include ha

theorem current_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k w : ℝ,
      (B.charge hp).spectrum.currentMass k w ≤
        2*(m:ℝ)^2*A.spectrum.currentMass (m*k) w + C*w^2 ∧
      ‖phaseSum m k‖^2 * A.spectrum.currentMass (m*k) w ≤
        2*(B.charge hp).spectrum.currentMass k w + C*w^2 := by
  obtain ⟨D,hd,hD⟩ := B.cutSum_error A ha
  have hχ := A.correlation.χ_pos
  refine ⟨2*A.correlation.χ⁻¹*D,by positivity,?_⟩
  intro k w
  rw [B.band_identity A ha hp,current_band]
  have hu := B.cutSum_mem k
  have hv := E.core.smul_mem (phaseSum m k) A.current
  have he := E.core.sub_mem hu hv
  have h₁ := E.band_add hv he (m*k) w
  have h₂ := E.band_sub hu he (m*k) w
  rw [add_sub_cancel, E.band_smul A.current] at h₁
  rw [sub_sub_cancel,E.band_smul A.current] at h₂
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A.correlation.χ⁻¹)).trans ?_
    have h₃ := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (phaseSum_bound m k) 2) (E.band_nonneg A.j (m*k) w)) (hD k (m*k) w)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ A.correlation.χ⁻¹)).trans_eq (by ring)
  rw [mul_left_comm]
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hD k (m*k) w) _)
    (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ A.correlation.χ⁻¹)).trans_eq (by ring)

theorem upper_transfer (h : UpperArc A.spectrum.currentMass) :
    UpperArc (B.charge hp).spectrum.currentMass := by
  obtain ⟨C,hc,hC⟩ := B.current_comparison A ha hp
  have := NeZero.pos m
  exact h.compare (b:=m) (a:=2*(m:ℝ)^2) (by positivity) hc fun k w => (hC k w).1

theorem lower_transfer (h : LowerArc A.spectrum.currentMass) :
    LowerArc (B.charge hp).spectrum.currentMass := by
  obtain ⟨C,hc,hC⟩ := B.current_comparison A ha hp
  obtain ⟨ε,hε,hnear⟩ := phaseSum_near m
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine LowerArc.compare ‹LowerArc A.spectrum.currentMass› (a:=8) (by norm_num) hm
    (show 0 ≤ 4*C by positivity) hε ?_
  intro k w hk
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hnear k hk) 2)
    (A.spectrum.currentMass_nonneg (m*k) w)
  linarith [(hC k w).2]

theorem transfer_arcs (h : Arcs A.spectrum.currentMass) :
    Arcs (B.charge hp).spectrum.currentMass :=
  ⟨B.upper_transfer A ha hp h.upper,B.lower_transfer A ha hp h.lower⟩

theorem transfer_laws (h : Arcs A.spectrum.currentMass) :
    Laws (B.charge hp).spectrum.symm (B.charge hp).correlation :=
  (B.charge hp).laws (B.transfer_arcs A ha hp h)

end Balance
end Kpz.ThermalTransport.Equilibrium
