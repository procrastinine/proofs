import Kpz.ThermalState.FusionTriangle
import Kpz.ThermalState.FusionTrace
import Kpz.Profile.ScatterTwoEigenvalues
import Kpz.Profile.ScatterUniversal
import Kpz.Profile.ScatterFlatten

/-!
# Top normalization of a rectangle acting on physical slots
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Kpz.Profile.Scatter Kpz.Yangian Kpz.ThermalVertex

variable {α : Type} [Fintype α] [DecidableEq α] {a s b m : ℕ}

def slotShift (p : Fin (b*m)) : ℝ := content p + ((b:ℝ)-m)/2

def slotGate (R : RectangleModule α d a s) (z : ℂ) (p : Fin (b*m)) :
    PairM α (Fin d) :=
  flatten (spectralFactor R.centered z (Complex.I * slotShift p))

def topFactor (a s : ℕ) (z : ℂ) (p : Fin (b*m)) :=
  z + Complex.I * (position a s b m p.divNat.val p.modNat.val:ℂ)

def topPolynomial (a s b m : ℕ) (z : ℂ) :=
  ∏ p : Fin (b*m), topFactor a s z p

lemma topFactor_eq (a s : ℕ) (hb : b ≤ d) (z : ℂ) (p : Fin (b*m)) :
    topFactor a s z p = (Complex.I * slotShift p + z) +
      Complex.I * ((level a s (row hb p):ℂ) - ((s : ℂ) - a) / 2) := by
  unfold topFactor position slotShift content level row
  simp only [Fin.val_castLE]
  split <;> push_cast <;> ring

lemma triangular_slot (R : RectangleModule α d a s) (hb : b ≤ d) (z : ℂ) :
    Triangular (slotGate (m:=m) R z) R.ξ (row hb) (topFactor a s z) := by
  have hh : Extremal R.centered R.ξ
      (fun j => (level a s j:ℂ) - ((s : ℂ)-a)/2) :=
    R.toPrimitive.highest.shift _
  have he (p : Fin (b*m)) (x y : Fin d) : entry x y (slotGate R z p) =
      spectralFactor R.centered z (Complex.I * slotShift p) x y := rfl
  constructor
  · intro p
    rw [he,spectralFactor,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,Matrix.smul_apply,add_mulVec,smul_mulVec,one_mulVec,
      smul_mulVec,hh.diag,smul_smul,← add_smul,topFactor_eq _ _ hb]
  · intro p x hx
    rw [he,spectralFactor,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply_ne hx.ne',smul_zero,zero_add,Matrix.smul_apply,smul_mulVec,
      hh.kill _ _ hx,smul_zero]

theorem top_polynomial (R : RectangleModule α d a s) (hb : b ≤ d) (z : ℂ)
    {ψ : Cfg d (b*m) → ℂ} (hn : ψ ≠ 0)
    (hw : Extremal (fun i j => Gfull d (b*m) j i) ψ (fun i => (level b m i:ℂ)))
    (hp : ∀ p, murphy p ψ = (content p:ℂ) • ψ) {g : ℂ}
    (he : orderedSlots (slotGate R z) *ᵥ (fun p => R.ξ p.1 * ψ p.2) =
      g • (fun p => R.ξ p.1 * ψ p.2)) :
    g = topPolynomial a s b m z := by
  have hR : R.ξ ≠ 0 := by
    intro h₀
    have hu := R.unit
    simp [h₀] at hu
  exact (triangular_slot R hb z).eigenvalue (SlotHighest.of_path hb hn hw hp) hR he

end Kpz.ThermalState.Fusion
