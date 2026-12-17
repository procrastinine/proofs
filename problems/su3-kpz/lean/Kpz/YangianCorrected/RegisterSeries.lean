import Kpz.YangianCorrected.RegisterCorner
import Kpz.YangianCorrected.PassageBounds

/-!
# Formal series of a symmetric spin on a physical interval

Each doublet is first shifted in the common inverse rapidity
parameter. The product is then compressed with the fixed inclusion
of the symmetric power. The resulting series is formally unitary.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

open PowerSeries

def coefficients (M : ℕ → Block (Mat α)) (s : ℕ) (i : Fin s) (n : ℕ) :=
  thA i (physical M n)

def formal (M : ℕ → Block (Mat α)) (s : ℕ) : PowerSeries (PairM (SymIdx 2 s) α) :=
  Jet.compressed (contraction α s) (coefficients M s) label

lemma factor_eq (M : ℕ → Block (Mat α)) (i : Fin s) (c : ℂ) :
    (register α s).factor M i c =
      Jet.doublet s c (coefficients M s i) := by
  rw [Slots.factor,slotSeries,substitute_doublet]
  congr 1
  funext k
  simp only [dilate,Function.comp_apply,place,coefficients,physical,map_smul]

lemma formal_eq (M : ℕ → Block (Mat α)) (s : ℕ) :
    formal M s = compress (reduce α s) ((register α s).whole M) := by
  have he : (register α s).whole M = Jet.productSeries (coefficients M s) label := by
    simp only [Slots.whole,product,List.ofFn_eq_map,factor_eq,Jet.productSeries]
  rw [he]
  rfl

theorem unitary_series (hm : Solution q j M) (hc : Compact q j) (hs : 0 < s) :
    Jet.reflected (formal M s) * formal M s = 1 := by
  rw [formal_eq]
  exact Slots.unitary (projects α s) projection_star (compatible α s) hm hc hs
    (corner α s) reduce_star

theorem coefficients_bound (M : ℕ → Block (Mat α)) (i : Fin s) (n : ℕ) :
    ‖coefficients M s i n‖ ≤ ‖physical M n‖ := by
  let F : PairM α (Fin 2) →⋆ₐ[ℂ] PairM α (Cfg 2 s) :=
    { thA i with map_star' := fun X => thA_conjTranspose i X }
  exact NonUnitalStarAlgHom.norm_apply_le F _

theorem coefficients_initial (hm : Solution q j M) (i : Fin s) :
    coefficients M s i 0 = 1 := by
  simp [coefficients,physical,dilate,hm.base]

end Kpz.Yangian.Corrected.Symmetric
