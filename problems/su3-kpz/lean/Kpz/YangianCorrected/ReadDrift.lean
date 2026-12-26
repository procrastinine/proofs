import Kpz.YangianCorrected.ReadProducts
import Kpz.YangianCorrected.ReadWindow

/-!
# From measurements to a bound for the commutator

Measurements distinguishing both signs control the original register.
When the sign is invisible, the commutator on two copies is enough.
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

namespace Probe.Reading
variable {I : Type*} {K : ℝ} {h : ℕ}
  (P : I → Probe K h) (size : I → ℝ) (hs : ∀ t, 0 ≤ size t)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

def ordinary : Reading P P where
  extend t := AlgHom.id ℂ _
  restrict t X := by change normalizedHS ⁅X,(P t).F⁆ ≤ 2*normalizedHS ⁅X,(P t).F⁆; linarith [normalizedHS_nonneg ⁅X,(P t).F⁆]
  size := size
  nonneg := hs

theorem ordinary_drift (hK : 0 ≤ K)
    (hh : ∀ i j, rotation P false hK 0 i j ∈ (ordinary P size hs).algebra) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, Rotor.drift (P t).F ((P t).G.at' 0) ≤ c*(ordinary P size hs).cost t := by
  let r := ordinary P size hs
  have h₁ (i j : Fin 2) := r.read (X:=fun t => (P t).G.at' 0 i j) (A:=field P hK 0 i j)
    (fun t => rfl) (hh i j)
  choose a ha he using h₁
  refine ⟨∑ i, ∑ j, a i j,sum_nonneg fun i _ => sum_nonneg fun j _ => ha i j,fun t => ?_⟩
  refine (drift_sum _ _).trans ?_
  simp only [Finset.sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => he i j t

theorem doubled_drift (hK : 0 ≤ K)
    (hh : ∀ i j k l, rotation (Copies.double ∘ P) false hK 0 i j*rotation (Copies.double ∘ P) false hK 0 k l ∈
      (doubled P size hs).algebra) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, Rotor.drift (Copies.double (P t)).F ((Copies.double (P t)).G.at' 0) ≤
      c*(doubled P size hs).cost t := by
  choose a ha he using doubled_products P size hs hK hh
  refine ⟨∑ i, ∑ j, ∑ m, a i j m,sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun m _ =>
    ha i j m,fun t => ?_⟩
  refine (drift_sum _ _).trans ?_
  simp only [Finset.sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (Copies.drift_entry (P t) i j).trans
    (sum_le_sum fun m _ => he i j m t)

end Probe.Reading
end Kpz.Yangian.Corrected
