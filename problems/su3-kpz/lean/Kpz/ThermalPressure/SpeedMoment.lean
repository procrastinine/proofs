import Kpz.ThermalPressure.SpinSusceptibility
import Kpz.ThermalFlow.CommonOverlap

/-!
# Equivalence of the pressure coefficient and the ordered charge moment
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
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare
variable (hc : width c + 1 ≤ m)

open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
variable {k : ℕ} (site : RowIndex k) {b : ℂ}
    (hv : V.act v ≠ 0) (hb : b * N = k)
    (ha : G.Cadj = 2 * k) (hρ : (ratio k (site.1.val+1) (site.2+1)).re = k * V.cT)

include hv

lemma channel_energy (i : Fin N) :
    bare (Q.cellEnergy hc) (Q.cellEnergy hc) 0 (endSpin Q m c i) 0 =
      (G.Cadj:ℂ)/4 * (((c 0 * V.cT + G.Cadj/2 *
        (1 / (∑ a, (v a)^2)) * Q.moment v c : ℝ) : ℂ)) := by
  have e := spin_response Q (Pi.single i 1) hc (Q.cellEnergy hc) 0
  rw [V.act_single,V.trace_orth,ite_eq_left rfl,Q.moment_ratio v hv _ c,
    show (∑ a, (Pi.single i (1:ℝ) a)^2) = (1:ℝ) by simp [Pi.single_apply]] at e
  rw [endSpin,colour,e]
  push_cast
  ring

/-- The scalar \(b\) multiplies the sum over an orthonormal Lie basis.
Here it can be complex. Only the real part of its product with the
dimension contributes to this energy. -/
theorem weighted_moment (b : ℂ) :
    (fullEnergy Q b hc).re = (b*N).re*G.Cadj/4 * (c 0 * V.cT + G.Cadj/2 *
      (1 / (∑ a, (v a)^2)) * Q.moment v c) := by
  unfold fullEnergy
  simp only [channel_energy Q v hc hv,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc]
  rw [show (4:ℂ)=(↑(4:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_div,Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

include hb in
/-- The defining-representation normalization is \(b N = k\). -/
theorem energy_moment :
    (fullEnergy Q b hc).re = (k:ℝ)*G.Cadj/4 * (c 0 * V.cT + G.Cadj/2 *
      (1 / (∑ a, (v a)^2)) * Q.moment v c) := by
  rw [weighted_moment Q v hc hv,hb,Complex.natCast_re]

include hb ha hρ in
theorem speed_moment :
    fullSpeed site Q b hc = -(k:ℝ) * Q.moment v c / ((∑ i, (v i)^2) / k) := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := site.1.isLt;omega)
  have hw := (length_positive v hv).ne'
  rw [fullSpeed,hρ,energy_moment Q v hc hv hb,ha]
  field_simp
  ring

end Kpz.ThermalPressure
