module

public import Mbl.Localization.Patterns
public import Mbl.Memory.Region

/-!
# Fixing the exterior labels

Replace all conserved labels outside a prescribed set by one fixed
value. The new matrix still agrees with the original one on the smaller
interval used for the spectral comparison. The number of replacements
is bounded in terms of the radius alone.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory.Ising

namespace Sector

variable {I α : Type*} [DecidableEq I] [Nonempty α] {S : Finset I}

/-- Keep the labels on S and fix all other labels to a default value. -/
def trim (S : Finset I) (τ : I → α) : I → α :=
  patch (σ := fun _ : I => α) S (fun k => τ k) (fun _ => Classical.arbitrary α)

theorem trim_eq {k : I} (hk : k ∈ S) (τ : I → α) : trim S τ k = τ k := by
  simp [trim, patch, hk]

theorem trim_congr {τ υ : I → α} (h : ∀ k ∈ S, τ k = υ k) :
    trim S τ = trim S υ := by
  funext k
  by_cases hk : k ∈ S
  · rw [trim_eq hk, trim_eq hk, h k hk]
  · simp [trim, patch, hk]

variable [Fintype I] {p : I → ℤ} {F : (I → α) → Matrix I I ℝ} {R : ℕ}

/-- Agreement on the inspected interval after fixing labels outside its
interaction neighborhood. -/
theorem trim_same (hf : LocalBackground p F R) (i : I) (n : ℕ) (τ : I → α) :
    SameOn (window (distance p i) (2 * n)) (F τ)
      (F (trim (window (distance p i) (2 * n + R)) τ)) :=
  hf.restrict fun _ hk => (trim_eq hk τ).symm

theorem trim_cover [Fintype α] (hp : Function.Injective p) (i : I) (R n : ℕ) :
    ∃ T : Finset (I → α), T.card ≤ patternCost α R ^ (n + 1) ∧
      ∀ τ, trim (window (distance p i) (2 * n + R)) τ ∈ T := by
  classical
  let S := window (distance p i) (2 * n + R)
  let extend := fun u : S → α =>
    patch (σ := fun _ : I => α) S u (fun _ => Classical.arbitrary α)
  refine ⟨Finset.univ.image extend, Finset.card_image_le.trans ?_, fun τ =>
    Finset.mem_image.mpr ⟨fun k : S => τ k, Finset.mem_univ _, rfl⟩⟩
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, patternCost, ← pow_mul]
  refine pow_le_pow_right₀ (Nat.succ_le_of_lt Fintype.card_pos) ?_
  refine (window_card hp i _).trans ?_
  nlinarith

end Sector

end Mbl.Localization
