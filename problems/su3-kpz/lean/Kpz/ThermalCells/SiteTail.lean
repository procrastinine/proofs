import Kpz.ThermalCells.CurrentTail
import Kpz.ThermalCells.Physical

/-!
# The first spatial moment of the current between two sites

The current through a cut inside a cell is a finite sum of bond observables of the chain of cells and
of their translates. Its correlations therefore have a first spatial moment that grows at most as the
square of the time. The variance of the integrated site current is then a Lipschitz function of the
momentum, with a constant that is polynomial in the time.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.ThermalState Kpz.Yangian Kpz.Yangian.Periodic
open scoped InnerProductSpace Kronecker

namespace Kpz.ThermalTransport.GibbsLimit

variable {d m : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β : ℝ}
  (G : GibbsLimit (openBond hh) β)

/-- The correlation of any two bond observables has a moderate first moment. -/
theorem probe_moderate (X Y : Two d) : G.equilibrium.Moderate (G.probe X) (G.probe Y) := by
  obtain ⟨D⟩ := Comparison.exists_comparison hh β
  have h₁ : (((1:ℂ)/2) • (X+Xᴴ))ᴴ = ((1:ℂ)/2) • (X+Xᴴ) := by
    rw [conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    norm_num
  have h₂ : ((Complex.I/2) • (X-Xᴴ))ᴴ = (Complex.I/2) • (X-Xᴴ) := by
    rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,← neg_sub X Xᴴ,smul_neg,
      ← neg_smul]
    congr 1
    simp [neg_div]
  have h₃ : X = ((1:ℂ)/2) • (X+Xᴴ) + (-Complex.I) • ((Complex.I/2) • (X-Xᴴ)) := by
    rw [smul_smul,show -Complex.I*(Complex.I/2) = 1/2 by
      rw [neg_mul,← mul_div_assoc,Complex.I_mul_I]; norm_num,← smul_add,add_add_sub_cancel,
      ← two_smul ℂ X,smul_smul]
    norm_num
  have h₄ : G.probe X = G.probe (((1:ℂ)/2) • (X+Xᴴ)) +
      (-Complex.I) • G.probe ((Complex.I/2) • (X-Xᴴ)) := by
    rw [← map_smul,← map_add,← h₃]
  rw [h₄]
  exact (D.moderate G _ Y h₁).add_left ((D.moderate G _ Y h₂).smul_left _)

variable [NeZero m] (he : (openBond hh).h = toCfg h) (q : Fin m → One d)
  (hi : Commute h (total (∑ i, q i)))
  (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1)) (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re)

/-- **The current between two sites of a cell** has a finite first moment that grows at most as the
square of the time. -/
theorem component_tempered : ∃ C : ℝ, 0 ≤ C ∧
    (G.equilibrium.induced m).Tempered (G.componentCharge he q hi hp).j C 2 := by
  refine Equilibrium.Moderate.tempered (Equilibrium.Moderate.induced fun i j => ?_)
  have h₁ (a : G.form.H) (ha : ∀ X, G.equilibrium.Moderate a (G.probe X)) (j : Fin m) :
      G.equilibrium.Moderate a ((G.components he q hi).cut j) :=
    ((Equilibrium.Moderate.sum_right _ fun l _ => ha _).shift_right _).add_right
      (Equilibrium.Moderate.sum_right _ fun l _ => ha _)
  have h₂ (X : Two d) (i : Fin m) :
      G.equilibrium.Moderate ((G.components he q hi).cut i) (G.probe X) :=
    ((Equilibrium.Moderate.sum_left _ fun l _ => G.probe_moderate _ _).shift_left _).add_left
      (Equilibrium.Moderate.sum_left _ fun l _ => G.probe_moderate _ _)
  exact ((h₁ _ (fun X => h₂ X i) j).smul_right _).smul_left _

end Kpz.ThermalTransport.GibbsLimit

namespace Kpz.Yangian.RationalSquare
open Kpz.ThermalTransport Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.LaxFamily

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

theorem physical_tempered (hv : V.act v ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ((Q.cellLimit hc β).equilibrium.induced m).Tempered (Q.physicalCharge hc v β hv).j C 2 :=
  GibbsLimit.component_tempered _ _ _ _ _

end Kpz.Yangian.RationalSquare
