import Kpz.ThermalCurrent.VertexIterate
import Kpz.ThermalCurrent.VertexBasis
import Kpz.ThermalCurrent.VertexLift

/-!
# Uniform error bounds for a current with spectator registers

The constants depend on the local interaction, its spin representation
and a fixed dual family on two sites. The dependence on interval
length and on the size of the new register is explicit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

variable [NeZero d] {η : Bond d} {x : ℕ}

theorem current_span (α : Type) [Fintype α] [DecidableEq α] (V : Rep G (Fin d))
    (v : Fin N → ℝ) :
    Multiplet (currents η V n x)
      (siteHom α _ (padL d 0 n x 2 (η.jcur2 (V.act v)))) := by
  rw [currents_lin η V v n x]
  exact Multiplet.span _ _ _

def CurrentDual (η : Bond d) (V : Rep G (Fin d)) (T : Fin N → Obs d 2) :=
  ∀ a b, ntr (T a * η.jcur2 (V.T b)) = if a = b then 1 else 0

theorem CurrentDual.pad {T : Fin N → Obs d 2} (ht : CurrentDual η V T) (hx : x+2 ≤ n) :
    Dual (currents η V n x) (fun a => padL d 0 n x 2 (T a)) := by
  intro a b
  rw [currents,← padL_mul hx, ntr_pad hx,ht a b]

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} {F : LaxData S ι}
    (h₁ : F.R1) (hs : 1 ≤ s) {B : FamilySize F} {T : Fin N → Obs d 2}

def stableCost (η : Bond d) (B : FamilySize F) (T : Fin N → Obs d 2) :=
  currentCost η B * ∑ a, ‖T a‖ * ‖S.V.T a‖

def averageCost (B : FamilySize F) :=
  3 * Real.pi / 2 * (cost S.V)^2 * coeffCost B

theorem stableCost_nonneg (η : Bond d) (B : FamilySize F) (T : Fin N → Obs d 2) :
    0 ≤ stableCost η B T := by
  have hc := currentCost_nonneg η B
  unfold stableCost
  positivity

omit [NeZero d] in
theorem averageCost_nonneg (B : FamilySize F) : 0 ≤ averageCost B := by
  have hc := coeffCost_nonneg B
  unfold averageCost
  positivity


variable [Nonempty (ι s)]

theorem stable (he : η.h = toCfg S.h) (h₂ : F.R2) (hb : B.Good s)
    (ht : CurrentDual η S.V T) (hx : x+2 ≤ n) :
    Stable (laxGate F h₁ s hs 0) (currents η S.V n x)
      (stableCost η B T * (1+2*(n:ℝ)) / s) := by
  intro γ _ _ X hx'
  obtain ⟨Y,hy,herr⟩ := Multiplet.scatter (ht.pad hx) hx' (sweep_current h₁ hs he h₂ hb hx)
  refine ⟨Y,hy,herr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))⟩
  have hc := currentCost_nonneg η B
  rw [stableCost,Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (mul_le_mul_of_nonneg_right (Kpz.Experiment.norm_padL_le hx 0 (T a))
    (by positivity : 0 ≤ currentCost η B * (1+2*(n:ℝ)) / s * ‖S.V.T a‖)).trans_eq (by ring)

theorem averaged (hb : B.Good s) (hp : 0 ≤ P) (hn : ntr P = 1)
    (hi : Block.SpinInvariant S.V P) :
    Averaged (laxGate F h₁ s hs 0) P (averageCost B * (n:ℝ)^2 / s) := by
  intro γ _ _ _ X
  refine (through_change (lax_linear F h₁ hs n) hp hn hi (lax_valid F h₁ hs)
    (div_nonneg (coeffCost_nonneg B) (Nat.cast_nonneg s)) (coefficient_comm hb) X).trans_eq ?_
  unfold averageCost
  ring

end Turn
end Kpz.ThermalCurrent
