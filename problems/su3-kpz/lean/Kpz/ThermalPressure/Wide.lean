import Kpz.ThermalPressure.Continuation

/-!
# Pressure asymptotics in a complex cone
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

def ConeBound (F : Family k) (J : ℂ) : Prop :=
  ∃ (Y : Family k) (M L : ℝ), 0 ≤ M ∧ ∀ i w, cone i.2 w → L ≤ scale i w →
    AnalyticAt ℂ (Y i) w ∧
    (Strip.inside w → Y i w = F i w) ∧
    ‖Y i w - J * leading i w‖ ≤ M * width i^2 / scale i w^5

lemma Estimate.output_bound {f g : ℂ → ℂ} {M : ℝ} {J : ℝ → ℂ}
    (h : Estimate f g M)
    (hg : g 0 = J t * leading i w ∧ deriv g 0 = deriv J t * leading i w ∧
      deriv (deriv g) 0 = deriv (deriv J) t * leading i w) (j : Fin 3) :
    ‖output f j - series J t j * leading i w‖ ≤ M := by
  fin_cases j
  · exact hg.1 ▸ h.constant
  · exact hg.2.1 ▸ h.linear
  · exact hg.2.2 ▸ h.quadratic

lemma output_estimate {T : Fin N → Mat α} {X : ℂ → Fin m → Term α d}
    (h : Disk (affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t)
      (Q.cellEnergy L.direction) r C)
    (ht : ∀ j l, ntr (T j * T l) = if j=l then (variance i:ℂ)*b else 0)
    (hx : JetBound m i w T V (X w) D) (hD : 0 < D)
    (hs : 16*C*(2*rateCost L t*D) ≤ scale i w) (h₄ : 4 ≤ scale i w) (j : Fin 3) :
    ‖transferPair L t (X w)‖ + ‖registerMap α Q m L.b (X w)‖ < 1 ∧
    curveGauge L t X w 0 ≠ 0 ∧
    ‖output (curveGauge L t X w) j - series (endEnergy L b) t j * leading i w‖ ≤
      pricing r C (2*rateCost L t*D) 1 * width i^2 / scale i w^5 := by
  let K := 2*rateCost L t*D
  have hK : 0 < K := by have := rateCost_pos L t; unfold K;positivity
  have hp := hx.approx hD L t
    (le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ 16*C by linarith [h.cost]) hK.le) hs) h₄
  have hu := quadratic_small h hK hs
  refine ⟨hp.actual.trans_lt (hp.small.trans_lt (by norm_num)),?_,?_⟩
  · have he : ‖curveGauge L t X w 0 - 1‖ ≤ 1/2 :=
      (h.gauge_quad (mem_ball_self h.radius) hp.size hp.small hp.actual
        hp.traceless.1 hp.traceless.2).trans hu
    intro hh
    rw [hh,zero_sub,norm_neg,norm_one] at he
    norm_num at he
  have ht₀ := magnitude_pos i w
  have ht₁ := magnitude_le i w
  have ht₂ := ht₁.trans (inv_le_one_of_one_le₀ (scale_one i w))
  have hd := pricing_bound h.radius h.cost hK.le ht₀.le ht₂ ht₁
  rw [magnitude_square,←mul_div_assoc] at hd
  exact ((h.estimate hp hu).mono hd).output_bound
    (density_eq (A:=endSpin Q m L.a) (B:=endSpin Q m L.b) h ht w) j

end Kpz.ThermalPressure
