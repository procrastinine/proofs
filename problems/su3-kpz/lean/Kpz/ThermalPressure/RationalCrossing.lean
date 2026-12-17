import Kpz.ThermalPressure.VarianceTest
import Kpz.ThermalHierarchy.Crossing

/-!
# Moving the common thermal zero

The statement applies to any rational square and every finite linear
combination of its charges with zero exchange coefficient. The leading
motion under a perturbation depends only on its exchange component.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots


def basisCharge (m j : ℕ) (hj : j + 2 < m) : Coeff m :=
  ⟨ThermalHierarchy.axis j, by
    rw [coefficients, Finsupp.mem_supported]
    intro n hn
    have h : n = j := by simpa [ThermalHierarchy.axis] using hn
    exact h.symm ▸ hj⟩

/-- The same temperature works for every spin direction. -/
def ThermalCrossing (Q : RationalSquare V) (e c : Flows) (slope : ℝ) : Prop :=
  ∃ β : ℝ → ℝ,
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 < β s ∧ Q.thermalZeros (s • e + c) = {β s}) ∧
    Tendsto (fun s : ℝ => β s / s) (𝓝[>] 0) (𝓝 slope)

variable (Q : RationalSquare V) (v : Fin N → ℝ) (hv : V.act v ≠ 0)
include hv

theorem rational_crossing (e : Flows) (x : Coeff m) (he : e 0 = 1) (hx : x.val 0 = 0)
    (hn : x.val ≠ 0) :
    ThermalCrossing Q e x.val (G.Cadj * Q.susceptibility v 0 / (2 * endVariance Q v x 0)) := by
  have S := Q.statics v hv
  have hρ : 0 < 2 * Q.susceptibility v 0 := mul_pos (by norm_num) (S.positive _)
  have hv₀ := variance_positive Q v x hv hn 0
  have ha := S.casimir
  have hA : 0 < 4/G.Cadj * endVariance Q v x 0 := by positivity
  have h₀ : ∀ s : ℝ, ThermalHierarchy.overlap (Q.moment v) G.Cadj (s • e + x.val) 0 =
      2 * Q.susceptibility v 0 * s := by
    intro s
    rw [S.trace_overlap]
    simp [he,hx]
  have h₁ := cut_slope Q v x hv
  rw [neg_mul] at h₁
  let a (s : ℝ) := CutPotential.crossing (Q.moment v) G.Cadj (s • e + x.val)
  refine ⟨a,?_,?_⟩
  · filter_upwards [S.potential.crossing_exists ha hρ hA h₀ h₁] with s hs
    refine ⟨hs.1,?_⟩
    ext t
    rw [Q.mem_thermalZeros v t hv]
    exact hs.2.2 t
  · have hr := S.potential.crossing_slope ha hρ hA h₀ h₁
    rwa [show 2 * Q.susceptibility v 0 / (4/G.Cadj * endVariance Q v x 0) =
      G.Cadj * Q.susceptibility v 0 / (2 * endVariance Q v x 0) by field_simp; ring] at hr

theorem current_crossing (e : Flows) (he : e 0 = 1) :
    0 < currentVariance Q.h8 (V.act v) ∧
    ThermalCrossing Q e (ThermalHierarchy.axis 1)
      (G.Cadj * Q.susceptibility v 0 / (2 * currentVariance Q.h8 (V.act v))) := by
  let x := basisCharge 4 1 (by decide)
  have hx : x.val 0 = 0 := by simp [x,basisCharge,ThermalHierarchy.axis]
  have hn : x.val ≠ 0 := by simp [x,basisCharge,ThermalHierarchy.axis]
  have h := rational_crossing Q v hv e x he hx hn
  have hp := variance_positive Q v x hv hn 0
  have hu : endVariance Q v x 0 = currentVariance Q.h8 (V.act v) := by
    rw [two_charge_variance Q v x 0 (by simp [x,basisCharge])]
    simp
  rw [hu] at h hp
  exact ⟨hp,h⟩

end Kpz.ThermalPressure
