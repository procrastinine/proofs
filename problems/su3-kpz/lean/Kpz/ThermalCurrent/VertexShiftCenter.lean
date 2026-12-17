import Kpz.ThermalCurrent.VertexShiftFactor
import Kpz.ThermalRegister.TraceRepeat

/-!
# One centering with a finite-wave error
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


/-- The required size of the exponential error for a chosen finite wave. -/
structure WaveReady (η : Bond d) (β B C : ℝ) (r J : ℕ) (M D τ : ℝ) : Prop where
  radius : 1 ≤ r
  leakage : StackLeakage η β B 2 C
  one : 1 ≤ C
  bound : 0 ≤ M
  dual : 0 ≤ D
  slack : 0 ≤ τ
  center : sliceCost η β B 2 * (1/2)^r * M ≤ D
  length : J * ((C * D + D) * (M + M)) ≤ τ^2

variable {B C τ E ε D' w : ℝ} {J : ℕ}

def removal (η : Bond d) (β B C D D' τ : ℝ) : ℝ :=
  (C*D + D') * splitCost η β B ^ 2 + τ

lemma Residual.recenter (hu : U.FixedEnds) (hb : U.B ≤ B)
    (g : WaveReady η β B C r J M D τ)
    (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : U.NormBound β A M)
    (hD : 0 ≤ D') (hh : U.HalfBound β b A (C*D)) (ho : U.HalfBound β (!b) A D') :
    U.Corrected β A r w J M D (removal η β B C D D' τ) := by
  let F (b' : Bool) := if b' = b then C*D else D'
  have hd := g.dual
  have hc : 0 ≤ C := zero_le_one.trans g.one
  have hF (b' : Bool) : 0 ≤ F b' := by unfold F; split <;> positivity
  have hA (b' : Bool) : U.HalfBound β b' A (F b') := by
    unfold F
    split_ifs with he
    · subst b'
      exact hh
    rw [show b' = !b from by cases b <;> cases b' <;> simp_all]
    exact ho
  obtain ⟨Y,_,hy,hY,ht,hp⟩ :=
    hu.centered_series β hb le_rfl g.radius hs hm hF hA
  have hd' (b' : Bool) := (hp b').mono g.center
  have hs' : ∀ᶠ n in atTop, Middle n r ((A-Y) n) :=
    (hs.and hy).mono fun _ hx => hx.1.sub hx.2
  have hhalf : U.HalfBound β b (A-Y) (C*D+D) := hh.sub (hd' b)
  have hpair : U.NormBound β (A-Y) (M+M) := hm.sub hY
  have hF' : F false + F true = C*D+D' := by cases b <;> simp [F,add_comm]
  rw [hF'] at ht
  refine ⟨Y,⟨hy,hY,hd'⟩,hs',ht.mono (le_add_of_nonneg_right g.slack),?_⟩
  let H := (C*D + D') * splitCost η β B ^ 2
  have hb' : U.NormBound β (A-Y) (min H (M+M)) := by
    rcases le_total H (M+M) with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_right H (M+M)) (show 0 ≤ C*D+D by positivity)) (Nat.cast_nonneg J)
  exact (of_half (w:=w) hu hs' hb' hhalf (by positivity) g.slack
    (hx.trans g.length)).wave.mono (mul_le_mul_of_nonneg_left
      (add_le_add_left (min_le_left H (M+M)) τ) (waveFactor_nonneg _ _))

end Train
end Kpz.ThermalTransport
