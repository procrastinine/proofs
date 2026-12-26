import Kpz.Hubbard.Boundary
import Kpz.ThermalCorrected.CorrectedTransport

/-!
# Transport of the spin in the Hubbard chain

The spin of the Hubbard chain satisfies the hypotheses of the transport theorem for a corrected spin charge: the bond current divided by the interaction is the correction, and the two
creation operators of a site form a doublet.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.LaxFamily Kpz.ThermalState Kpz.Yangian.Corrected Kpz.Rows Kpz.Setting Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.Profile Kpz.ThermalCorrected Kpz.ThermalCurrent
open Axis Complex
open Kpz.Yangian (One)

/-- The two creation operators of a site turn into each other under spin rotations. -/
def creators : Pointer (Cartesian.basis spin) where
  D j := cast (site j)ᵀ
  turned a j := by
    have h : ∀ (a : Axis) (j : Fin 2), spinTable a*(site j)ᵀ = (site j)ᵀ*spinTable a+∑ i, flip a i j•(site i)ᵀ := by
      intro a
      cases a <;> decide
    have k (i : Fin 2) : (Fundamental.T a : Fundamental.Block ℂ) i j•cast (site i)ᵀ = cast (flip a i j•(site i)ᵀ) := by
      rw [map_zsmul,← Int.cast_smul_eq_zsmul ℂ,← doublet_flip]
      cases a <;> rfl
    rw [spin_basis]
    simp only [k]
    rw [← map_sum,← map_mul,← map_mul,← map_add,h a j]
  dual i := (2:ℂ)⁻¹•cast (site i)ᵀ
  pairing i j := by
    have h : ∀ i j : Fin 2, ∑ x, ∑ y, (site i)ᵀ x y*(site j)ᵀ x y = if i = j then 2 else 0 := by decide
    have k (x y : Fin 4) : ((2:ℂ)⁻¹•cast (site i)ᵀ) x y*cast (site j)ᵀ x y = 2⁻¹*(((site i)ᵀ x y*(site j)ᵀ x y : ℤ):ℂ) := by
      rw [Int.cast_mul,← mul_assoc]
      rfl
    simp only [k,← mul_sum]
    have hc := congrArg (Int.cast : ℤ → ℂ) (h i j)
    push_cast at hc
    push_cast
    rw [hc]
    split <;> simp

theorem spin_square : spin 2*spin 2 = (4:ℂ)⁻¹•cast (weight*weight) := by
  change ((2:ℂ)⁻¹•cast weight)*((2:ℂ)⁻¹•cast weight) = _
  rw [smul_mul_smul_comm,← map_mul]
  congr 1
  norm_num

theorem spin_variance : ntr (spin 2*spin 2) = 1/8 := by
  have h : trace (weight*weight) = 2 := by decide
  have k : trace (cast (weight*weight)) = ((trace (weight*weight) : ℤ):ℂ) := (map_sum (Int.castRingHom ℂ) _ _).symm
  rw [spin_square,ntr,trace_smul,k,h,Fintype.card_fin]
  norm_num

theorem spin_ne : spin 2 ≠ 0 := by
  intro h
  have hs := spin_variance
  rw [h,mul_zero,ntr,trace_zero,mul_zero] at hs
  norm_num at hs

/-- The overlap of the spin current of the Hubbard chain with its corrected charge as a function of the inverse temperature. -/
def spinOverlap (U μ : ℝ) : ℝ → ℝ := (spinPattern U).coupling (ends U μ) (2/U) (hubbard U μ)

/-- Superdiffusion of the spin in the Hubbard chain at every nonzero interaction. The upper bound is valid at all temperatures, and the three laws with the exponent three halves are valid
away from the zeros of the overlap, which form a locally finite set that does not contain infinite temperature. -/
theorem spin_transport {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    AnalyticOnNhd ℝ (spinOverlap U μ) Set.univ ∧ spinOverlap U μ 0 = 1/(4*U) ∧ (∀ K : Set ℝ, IsCompact K → {β ∈ K | spinOverlap U μ β = 0}.Finite) ∧
    (∀ β v, ∀ hv : FiniteRow.component spin v ≠ 0, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 →
      (thermalCharge (hubbard U μ) β (FiniteRow.component spin v) ((hubbard_isotropic U μ).component_conserved v) ((hubbard_isotropic U μ).component_trace v) hv).spectrum.symm.currentMass k w ≤ C*w^(2/3-ε)) ∧
    (∀ β, spinOverlap U μ β ≠ 0 → ∀ v, FiniteRow.component spin v ≠ 0 → ThreeHalves (hubbard U μ) (FiniteRow.component spin v) β) := by
  obtain ⟨h₁,h₂,h₀,h₅,h₆⟩ := corrected_transport (hubbard_isotropic U μ) (spin_boundary U μ hU) (spin_passes U (2/U)) (fun c => match c with | none => Nat.le_succ 1 | some _ => le_rfl) spin_ne
  have h₄ := (h₀ (div_ne_zero two_ne_zero hU)).2
  refine ⟨h₁,h₂.trans ?_,h₄,h₅,h₆⟩
  rw [spin_variance]
  norm_num
  field_simp
  norm_num

end Kpz.Hubbard
