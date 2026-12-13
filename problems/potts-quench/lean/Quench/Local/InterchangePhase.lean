module

public import Quench.Local.ConditionalFlip
public import Mathlib.Tactic.FieldSimp

/-!
# A unitary implementing the interchange of two Potts couplings

For every phase pair the gate on the middle site is the identity
plus a scalar multiple of the matrix of ones. We include the case
in which both polynomials used to determine the phase vanish.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix ComplexConjugate
namespace Swap

def UnitPhase (z : ℂ) : Prop := z * conj z = 1

def energy (Q z : ℂ) := Q - (z-1) * conj (z-1)

def L (Q z w : ℂ) := Q * z + (z-1) * (w-1)

structure Coeff (Q z w s : ℂ) : Prop where
  left : s * L Q z w = w - z
  right : s * conj (L Q w z) = conj z - conj w
  iso : s + conj s + Q * s * conj s = 0

variable {Q z w s : ℂ}

theorem dual (hQ : conj Q = Q) (hz : UnitPhase z) (hw : UnitPhase w) :
    z * w * conj (L Q z w) = L Q w z := by
  unfold L
  rw [map_add, map_mul, map_mul, map_sub, map_one, map_sub, map_one, hQ]
  unfold UnitPhase at *
  linear_combination (Q * w + w * (conj w - 1)) * hz + (1 - z) * hw

theorem left_right (hQ : conj Q = Q) (hz : UnitPhase z) (hw : UnitPhase w) :
    L Q z w * conj (L Q z w) = L Q w z * conj (L Q w z) := by
  calc
    _ = w * z * conj (L Q w z) * conj (L Q z w) := by rw [dual hQ hw hz]
    _ = z * w * conj (L Q z w) * conj (L Q w z) := by ring
    _ = _ := by rw [dual hQ hz hw]

theorem coeff_exists (hQ : conj Q = Q) (hn : Q ≠ 0) (hz : UnitPhase z)
    (hw : UnitPhase w) : ∃ s, Coeff Q z w s := by
  by_cases h : L Q z w = 0
  · have he := (dual hQ hz hw).symm
    rw [h, map_zero, mul_zero] at he
    have heq : w = z := by
      apply mul_left_cancel₀ hn
      unfold L at h he
      linear_combination he - h
    subst w
    exact ⟨0, by constructor <;> simp⟩
  let t := (w-z) / L Q z w
  have ht : t * L Q z w = w-z := div_mul_cancel₀ _ h
  have hk : t * conj (L Q w z) = conj z - conj w := by
    apply mul_right_cancel₀ h
    rw [mul_right_comm, ht]
    conv_rhs => rw [← dual hQ hw hz]
    unfold UnitPhase at *
    linear_combination conj (L Q w z) * (-w * hz + z * hw)
  have hl : (1 + Q*t) * L Q z w = L Q w z := by
    rw [add_mul, one_mul, mul_assoc, ht]
    unfold L; ring
  refine ⟨t, ht, hk, ?_⟩
  have hi := left_right hQ hz hw
  rw [← hl, map_mul, map_add, map_one, map_mul, hQ] at hi
  apply mul_left_cancel₀ (mul_ne_zero hn (mul_ne_zero h (show conj (L Q z w) ≠ 0 by simpa)))
  rw [mul_zero]
  linear_combination -hi

variable {C : Type*} [Fintype C] [DecidableEq C]

def ones (C : Type*) : Matrix C C ℂ := .of (fun _ _ => 1)

def gate (C : Type*) [DecidableEq C] (s : ℂ) : Matrix C C ℂ :=
  1 + s • ones C

theorem ones_sq (C : Type*) [Fintype C] :
    ones C * ones C = (Fintype.card C : ℂ) • ones C := by
  ext i j
  simp [ones, Matrix.mul_apply]

theorem star_gate (s : ℂ) : star (gate C s) = gate C (conj s) := by
  have ho : star (ones C) = ones C := by
    ext i j
    simp [ones]
  rw [gate, star_add, star_one, star_smul, ho, Complex.star_def, gate]

theorem gate_mult (s t : ℂ) :
    gate C s * gate C t = gate C (s + t + Fintype.card C * s * t) := by
  unfold gate
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, ones_sq, smul_smul,
    smul_smul, ← add_assoc, add_assoc (1 : Matrix C C ℂ), ← add_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem Coeff.unitary (h : Coeff (Fintype.card C) z w s) :
    star (gate C s) * gate C s = 1 ∧ gate C s * star (gate C s) = 1 := by
  have hi : conj s + s + (Fintype.card C : ℂ) * conj s * s = 0 := by
    linear_combination h.iso
  rw [star_gate, gate_mult, gate_mult, hi, h.iso]
  simp [gate]
end Swap

end Quench.LocalQuench
end
