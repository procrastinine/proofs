import Kpz.ThermalCurrent.VertexShiftCorrected

/-!
# A single wave factor for all centering errors
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


variable {w τ E : ℝ} {J : ℕ}

lemma waveFactor_ge (r J : ℕ) : Real.sqrt J ≤ waveFactor r J :=
  le_mul_of_one_le_left (Real.sqrt_nonneg _) (by simp)

lemma wave_factor (r : ℕ) (hM : 0 ≤ M) (_hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (he : J*(D*M) ≤ τ^2) :
    Real.sqrt ((2*(r:ℝ)+1)*J)*M + J*Real.sqrt (D*M) ≤ waveFactor r J * (M+τ) := by
  have hr : (1:ℝ) ≤ (2*r+1:ℝ) := by simp
  rw [Real.sqrt_mul (by positivity),mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hM) ?_
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr hr)) (Real.sqrt_nonneg _)
  have hh : Real.sqrt J * Real.sqrt (D*M) ≤ τ := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨hτ,he⟩
  calc
    _ = Real.sqrt J * (Real.sqrt J * Real.sqrt (D*M)) := by
      rw [← mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := mul_le_mul (waveFactor_ge r J) hh (by positivity) (waveFactor_nonneg _ _)

lemma Residual.of_half (hu : U.FixedEnds) (hs : ∀ᶠ n in atTop, Middle n r (A n))
    (hm : U.NormBound β A M) (hp : U.HalfBound β b A D)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (he : J*(D*M) ≤ τ^2) :
    U.Residual β A r w J (M+τ) :=
  ⟨hs,hm.mono (le_add_of_nonneg_right hτ),
    (wave_bound hu (U.localCut_of_middle β hs hm) hs hm hp hD w J).mono
      (wave_factor r hm.nonneg hD hτ he)⟩

lemma Corrected.wave (h : U.Corrected β A r w J M D E) (hu : U.FixedEnds)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (he : J*(D*M) ≤ τ^2) :
    U.NormBound β (waveCut R A w J) (waveFactor r J * (E + (M+τ))) := by
  obtain ⟨Y,hy,ht⟩ := h
  have hc := Residual.of_half (w:=w) hu hy.middle hy.norm (hy.projections true) hD hτ he
  have hh := ht.add hc
  rw [sub_add_cancel] at hh
  exact hh.wave


end Train
end Kpz.ThermalTransport
