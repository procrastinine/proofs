import Kpz.ThermalRegister.SymmetricRatios
import Kpz.ThermalCurrent.SymmetricSize

/-!
# Uniform thermal register estimates for SU(d)

For a defining or exterior-power physical representation the auxiliary
register is the same symmetric power. Its sector ratios and dimension
have a common polynomial bound. Only spin invariance of the thermal
bond is used in the register estimate.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


open Kpz.Experiment Kpz.Singlet Kpz.ThermalState Kpz.ThermalCurrent Kpz.ThermalTransport

/-- Thermal register estimate for the permutation chain. -/
theorem permutation_buffer [NeZero d] {η : Bond d} (he : η.h = toCfg S.h)
    (β : ℝ) (hS : IsDefiningSU S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s, ∀ hs : 1 ≤ s,
      BufferDecay K (6*d+1) s
        (weightedStep η β (laxGate (permData S hS) (perm_R1 hS) s hs 0)) ∧
      BufferDecay K (6*d+1) s
        (reverseWeight η β (laxGate (permData S hS) (perm_R1 hS) s hs 0)) :=
  lax_buffer he β (perm_R1 hS) (perm_R5 hS) (fun s _ => sym_dim S.two_le s)
    (fun s _ => symmetric_criterion S.V S.two_le hS s)

/-- Thermal register estimate for every nontrivial exterior power. -/
theorem exterior_buffer {a n : ℕ} [NeZero n] {T : Setting N n} {η : Bond n}
    (he : η.h = toCfg T.h) (β : ℝ) (D : Rep T.𝔤 (Fin d)) (hd : 2 ≤ d)
    (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)
    (hV : ∀ b, T.V.T b = wedgeOf w (D.T b)) (ha : 1 ≤ a) (had : a+1 ≤ d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s, ∀ hs : 1 ≤ s,
      BufferDecay K (6*d+1) s
        (weightedStep η β (laxGate (wedgeData D hd hD a) (wedge_R1 D hd hD w hV) s hs 0)) ∧
      BufferDecay K (6*d+1) s
        (reverseWeight η β (laxGate (wedgeData D hd hD a) (wedge_R1 D hd hD w hV) s hs 0)) :=
  lax_buffer he β (wedge_R1 D hd hD w hV) (wedge_R5 D hd hD w hV ha had)
    (fun s _ => sym_dim hd s) (fun s _ => symmetric_criterion D hd hD s)

end Kpz.ThermalRegister
