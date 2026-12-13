module

public import Quench.Potts.RowFirst
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The first energy in each nontrivial cyclic colour charge

The character need not be primitive. In particular the four-colour
result includes the order-two charge alongside the two order-four
charges. The overlap uses a bilinear pairing, so the factor ζ raised to
the colour index detects eigenvalue ζ.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {Q : ℕ} {ζ : ℂ}

def characterSpin (Q : ℕ) (ζ : ℂ) (i : Fin Q) := ζ ^ i.val

theorem character_shift (hζ : ζ ^ Q = 1) (i : Fin Q) :
    characterSpin Q ζ (finRotate Q i) = ζ * characterSpin Q ζ i := by
  unfold characterSpin
  cases Q with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.lastCases with
    | last =>
      rw [finRotate_last, Fin.val_zero, Fin.val_last, pow_zero, ← pow_succ', hζ]
    | cast i =>
      rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt,
        Fin.val_succ, Fin.val_castSucc, pow_succ']

theorem character_centred (hζ : ζ ^ Q = 1) (hne : ζ ≠ 1) :
    ∑ i, (characterSpin Q ζ i).re = 0 := by
  have he : ζ * (∑ i, characterSpin Q ζ i) = 1 * ∑ i, characterSpin Q ζ i := by
    rw [one_mul, mul_sum]
    simp only [← character_shift hζ, Equiv.sum_comp]
  rw [← Complex.re_sum, (mul_eq_mul_right_iff.mp he).resolve_left hne, Complex.zero_re]

theorem character_nonzero [NeZero Q] (ζ : ℂ) :
    (fun i => (characterSpin Q ζ i).re) ≠ 0 := by
  intro h
  have he := congrFun h 0
  simp [characterSpin] at he

def principalCharge (Q : ℕ) := Complex.exp (2 * Real.pi * Complex.I / Q)

theorem principal_charge (hQ : 2 ≤ Q) :
    principalCharge Q ^ Q = 1 ∧ principalCharge Q ≠ 1 := by
  have hp := Complex.isPrimitiveRoot_exp Q (by omega)
  exact ⟨hp.pow_eq_one, hp.ne_one hQ⟩

namespace Vacuum

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {s : Equiv.Perm J}
  (Ω : Vacuum s (Fin Q))

theorem first_charge (hQ : 2 ≤ Q) (hζ : ζ ^ Q = 1) (hne : ζ ≠ 1) :
    ∃ L : RowLine (Fin Q) s, Ω.energy < L.energy ∧
      (∀ K : RowLine (Fin Q) s, Ω.energy < K.energy → L.energy ≤ K.energy) ∧
      (relabel J (finRotate Q)).map Complex.ofReal *ᵥ L.v = ζ • L.v ∧
      L.momentum = 0 ∧ Ω.uniformSpin (characterSpin Q ζ) ⬝ᵥ L.v ≠ 0 := by
  let : NeZero Q := ⟨by omega⟩
  exact Ω.charged_first (by rw [q,Fintype.card_fin]; exact_mod_cast hQ)
    (finRotate Q) _ (character_shift hζ) (character_centred hζ hne) (character_nonzero ζ)

theorem charge_below (hQ : 2 ≤ Q) (hζ : ζ ^ Q = 1) (hne : ζ ≠ 1)
    (K : RowLine (Fin Q) s) (h : Ω.energy < K.energy) :
    ∃ L : RowLine (Fin Q) s, Ω.energy < L.energy ∧ L.energy ≤ K.energy ∧
      (relabel J (finRotate Q)).map Complex.ofReal *ᵥ L.v = ζ • L.v ∧ L.momentum = 0 := by
  obtain ⟨L,hL,hl,hc,hm,_⟩ := Ω.first_charge hQ hζ hne
  exact ⟨L,hL,hl K h,hc,hm⟩

end Vacuum

end Quench.Potts
