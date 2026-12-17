import Kpz.ThermalPressure.WeightSystem
import Kpz.ThermalPressure.ThermalPoisson

/-!
# Poisson representation on every rectangular thermal chart
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}

open Real
variable {P F : Family k} {j : ℕ} {Z : ℝ → Family k}

def normalizedWeight (F : Family k) (j : ℕ) :=
  (((-1:ℂ)^j / ((2*π:ℝ):ℂ)) • species F j : Family k)

/-- Exact integral identity equivalent to the regular part and the normalized
contact term on the two edges of the strip. -/
def KernelIdentity (site : RowIndex k) (P F : Family k) (c : Flows) (j : ℕ) :=
  PoissonGreen site (normalizedWeight F j) (P*normalizedWeight F j) (stripProfile c j)

lemma KernelIdentity.of_raw
    (h : PoissonGreen site (species F j) (P*species F j)
      (((-1:ℝ)^j*(2*π)) • stripProfile c j)) :
    KernelIdentity site P F c j := by
  have hs := h.scale ((-1:ℝ)^j / (2*π))
  have he : (-1:ℝ)^j/(2*π) * ((-1:ℝ)^j*(2*π)) = 1 := by
    rw [div_mul_eq_mul_div,←mul_assoc,←mul_pow]
    simp [pi_ne_zero]
  rw [smul_smul,he,one_smul] at hs
  unfold KernelIdentity normalizedWeight
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
    using hs
variable {u : ℕ} (h : ∀ i, Chart (rows i) (A i) i u)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))

include h ht hm hl

theorem chart_kernel (L : Line Q m) (t : ℝ) :
    let Y := tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t
    KernelIdentity site (mixedWeight (Y 0)) (Y 1) L.b 0 := by
  have he (u : ℝ) : Equation (ratios L rows u)
      (line (source (siteSource site atoms edge) L.a)
        (source (siteSource site atoms edge) L.b) u) := by
    rw [←source_line]
    exact hl.equation L u
  apply KernelIdentity.of_raw
  have hs (F : Family k) : species F 0 = F := by funext i;simp [species]
  rw [hs,stripProfile,pow_zero,one_mul,one_smul,iteratedDeriv_zero]
  exact tangent_poisson (hl.regular L) hm he (chart_width h ht hm hl L t 1)

theorem chart_time_kernel (x : Coeff m) (β : ℝ) :
    let Z := ratios (affine Q 0 x) rows
    let M := siteSource site atoms edge
    let P := mixedWeight (tiltJet Z M 0 x.val β 0)
    KernelIdentity site P (dividedTilt Z M x.val β) x.val 1 := by
  let L := affine Q 0 x
  let Z := ratios L rows
  let M := siteSource site atoms edge
  have he (u : ℝ) : Equation (Z u) (line (source M 0) (source M x.val) u) := by
    rw [←source_line]
    exact hl.equation L u
  apply KernelIdentity.of_raw
  change PoissonGreen site (species (dividedTilt Z M x.val β) 1)
    (mixedWeight (tiltJet Z M 0 x.val β 0)*species (dividedTilt Z M x.val β) 1)
    (((-1:ℝ)^1*(2*π)) • stripProfile x.val 1)
  by_cases hβ : β = 0
  · subst β
    have hp := probability_origin (show L.a = 0 from rfl) rows M
    change mixedWeight (tiltJet Z M 0 x.val 0 0) = priorWeight at hp
    have hp₁ := tangent_poisson (hl.regular L) hm he (chart_width h ht hm hl L 0 1)
    dsimp only at hp₁
    rw [hp] at hp₁
    have hw := (chart_weights h ht hm hl L 0).2
    have hs := hp₁.prior_higher hw.smooth (hw.expansion.jet_bound hw.smooth)
      ((stripSource_smooth x.val).const_smul (2*π)) 1
    rw [hp,dividedTilt,ite_eq_left rfl]
    convert hs using 1
    funext y
    simp only [stripProfile,Pi.smul_apply,smul_eq_mul,iteratedDeriv_const_smul_field,pow_one]
    ring
  have hu := rapid_poisson (hl.regular L) hm he (chart_width h ht hm hl L β 0)
  dsimp only at hu
  rw [zero_add,stripProfile_smul hβ] at hu
  have hs := hu.scale β⁻¹
  have hw : species (dividedTilt Z M x.val β) 1 =
      ((β⁻¹:ℝ):ℂ) • species (tiltJet Z M 0 x.val β 0) 1 := by
    funext i u
    simp only [species,iteratedDeriv_one,dividedTilt,ite_eq_right hβ,
      Complex.ofReal_inv,Pi.smul_apply]
    exact deriv_const_mul_field _
  rw [hw,pow_one,neg_one_mul]
  rw [smul_comm (-(2*π)),inv_smul_smul₀ hβ] at hs
  exact hs

end Kpz.ThermalPressure
