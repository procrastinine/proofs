import Kpz.YangianCorrected.SensorDrift

/-!
# The cost of the join

For two windows of definite parity the enlarged join acts identically
on both copies. Restricting the strong estimate and testing the weak
estimate on just the first copy gives the two required bounds.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}

namespace Frame
variable {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {C : ℝ} (x : Frame W₁ W₂ W K h C)

variable (p : Sensor S₁ S₂) (F : Mat x.α)

structure Estimate (c : ℝ) (E : Mat x.α) : Prop where
  norm : ‖E‖ ≤ c*Real.sqrt x.δ
  lie_norm : normalizedHS ⁅E,F⁆ ≤ c*Real.sqrt x.δ*x.cost p F
  pairing : ∀ (Q : Mat x.α) q, (x.probe F).Test true Q q → ‖ntr (⁅E,F⁆*Q)‖ ≤ c*x.δ*x.cost p F*q

theorem estimate_single (hp : Spin.Reads S₂ p.D false) {c : ℝ} (hc : 0 ≤ c)
    {E : Mat x.α} (hs : ∀ b, (x.probe F).Small b c E) : x.Estimate p F (6*c) E := by
  have h : x.cost p F = (x.probe F).load := by rw [cost,movement,ite_eq_left (@hp)]; rfl
  have h₁ (b) := (hs b).mono (show c ≤ 6*c by linarith)
  refine ⟨(h₁ false).norm,?_,fun Q q hq => ?_⟩
  · rw [h]
    exact (h₁ false).lie_norm
  · rw [h]
    exact (h₁ true).pairing Q q hq

theorem estimate_double (hp : ¬ Spin.Reads S₂ p.D false) {c : ℝ} (hc : 0 ≤ c)
    {E : Mat x.α} (hs : (x.probe F).Small false c E)
    (hd : ∀ b, (Copies.double (x.probe F)).Small b c (auxHom x.α (Fin 2) E)) : x.Estimate p F (6*c) E := by
  have hδ := x.pos
  have hc' : c ≤ 6*c := by linarith
  have h := x.double_cost p F hp
  refine ⟨(hs.mono hc').norm,?_,fun Q q hq => ?_⟩
  · refine (Copies.restriction F (Copies.companion (x.probe F)) E).trans ?_
    refine (mul_le_mul_of_nonneg_left (hd false).lie_norm zero_le_two).trans ?_
    change 2*(c*Real.sqrt x.δ*(Copies.double (x.probe F)).load) ≤ _
    linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc (Real.sqrt_nonneg x.δ))]
  · rw [Copies.trace_test F (Copies.companion (x.probe F)) E Q]
    refine (mul_le_mul_of_nonneg_left ((hd true).pairing _ q (Copies.test hq _)) zero_le_two).trans ?_
    change 2*(c*x.δ*(Copies.double (x.probe F)).load*q) ≤ _
    have hq₀ := hq.nonneg
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ c*x.δ*q by positivity)]

variable (W₁ W₂ W K h C)

theorem sensor_small (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Frame W₁ W₂ W K h C) (F : Mat x.α) (i j),
      (x.probe F).Tame c (blocks x.Jᴴ i j) ∧ x.Estimate p F c (blocks (x.J-1) i j) := by
  obtain ⟨c,hc,hs⟩ := small_join W₁ W₂ W K h C hC hK
  refine ⟨6*c,by positivity,fun y A i j => ⟨(hs y A i j).1.mono (by linarith),?_⟩⟩
  by_cases hp : Spin.Reads S₂ p.D false
  · exact y.estimate_single p A hp hc (hs y A i j).2
  obtain ⟨m,n,h₁,h₂,-⟩ := p.detects.resolve_left hp
  refine y.estimate_double p A hp hc ((hs y A i j).2 false) (fun b => ?_)
  let y' := y.doubled h₁ h₂ hC
  let A' := Copies.pair A (Copies.companion (y.probe A))
  have he : auxHom y.α (Fin 2) (blocks (y.J-1) i j) = blocks (y'.J-1) i j := by
    have hj : y'.J-1 = mark (y.J-1) 0 := by
      change (y.doubled h₁ h₂ hC).J-1 = _
      rw [doubled_join,mark_zero,mark_zero,map_sub,map_one]
      rfl
    rw [hj,mark_zero]
    rfl
  rw [he]
  exact (hs y' A' i j).2 b

end Frame
end StringAtlas
end Kpz.Yangian.Corrected
