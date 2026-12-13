module

public import Quench.FK.Exterior

/-!
# From all uncoloured wirings to an arbitrary exterior spin pattern

A decreasing event in the surrounding region may prevent connections
through the inner box. Only a lower bound on the probability of this
event is needed. Positive association controls the price of imposing
the colour pattern, even for an extremely unlikely pattern.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

namespace Model

variable (P : Model V E) (r s : Setoid V) (A B : Finset E) (x : I → V)

/-- In the planar application the event is a surrounding dual circuit.
Its separation property is recorded only for the chosen outer marks. -/
structure Screen (ε : ℝ) where
  event : Finset E → Prop
  decreasing : ∀ {ω ξ}, ω ⊆ ξ → event ξ → event ω
  blocks : ∀ ω ⊆ A ∪ B, event ω → Apart x (P.record r B ω) →
    Apart x (r ⊔ s ⊔ links P.ends ω)
  probability : ε ≤ P.mean (r ⊔ s) (A ∪ B) (fun ω => if event ω then 1 else 0)

omit [DecidableEq V] in
theorem Screen.bound {P : Model V E} {r s : Setoid V} {A B : Finset E}
    {x : I → V} {ε : ℝ} (D : P.Screen r s A B x ε) :
    ε * P.total (r ⊔ s) (A ∪ B) (fun ω => separated x (P.record r B ω)) ≤
      P.total (r ⊔ s) (A ∪ B) (fun ω => separated x (r ⊔ s ⊔ links P.ends ω)) := by
  let f : Finset E → ℝ := fun ω => if D.event ω then 1 else 0
  let g : Finset E → ℝ := fun ω => separated x (P.record r B ω)
  have hf : Antitone f := by
    intro ω ξ h
    by_cases hξ : D.event ξ
    · simp [f, hξ, D.decreasing h hξ]
    · simp only [f, ite_eq_right hξ]
      split <;> simp
  have hg : Antitone g := fun _ _ h => separated_anti x (P.record_order le_rfl B h)
  have hs (ω : Finset E) (hω : ω ⊆ A ∪ B) :
      f ω * g ω ≤ separated x (r ⊔ s ⊔ links P.ends ω) := by
    by_cases he : D.event ω
    · by_cases ha : Apart x (P.record r B ω)
      · simp [f, g, he, separated, ha, D.blocks ω hω he ha]
      · simp only [f, he, ite_eq_left, g, show separated x (P.record r B ω) = 0 by
          simp [separated, ha], mul_zero]
        exact separated_nonneg _ _
    · exact (show f ω * g ω = 0 by simp [f, he]).le.trans (separated_nonneg _ _)
  have h₁ := mul_le_mul_of_nonneg_right D.probability (P.mean_nonneg (r ⊔ s) (A ∪ B)
    (f := g) fun _ _ => separated_nonneg _ _)
  have h₂ := sub_nonneg.mp (P.cov_decreasing (A ∪ B) (r ⊔ s) hf hg)
  have h := h₁.trans (h₂.trans (P.mean_mono _ _ hs))
  unfold mean g at h
  rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (P.Z_pos _ _)] at h

variable [Fintype I] [Fintype C] [DecidableEq C] [Nonempty C]

omit [DecidableEq E] in
theorem pins_positive (T : Finset E) (hq : P.q = Potts.q C)
    {d : I → C} (hd : Function.Injective d) (hr : Apart x r) :
    0 < P.spinTotal r T (pins x d) := by
  have hp : 0 < Potts.q C := hq ▸ P.q_pos
  apply pos_of_mul_pos_right _ (pow_pos hp (Fintype.card I)).le
  rw [pins_partition _ _ _ hq x hd]
  refine sum_pos' (fun ω _ => mul_nonneg (P.weight_nonneg r ω) (separated_nonneg _ _))
    ⟨∅, mem_powerset.mpr (empty_subset _), ?_⟩
  simp [separated, hr, pow_pos P.q_pos]

/-- The constants depend on the number of colours and the screen
probability. In particular there is no inverse probability of the
specified spin pattern on the right. -/
theorem fixed_colours (hAB : Disjoint A B) (hq : P.q = Potts.q C)
    {d : I → C} (hd : Function.Injective d) (hr : Apart x (r ⊔ s))
    {f : (V → C) → ℝ} (hf : Invariant f) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (D : P.Screen r s A B x ε)
    (hu : ∀ ξ ⊆ B, ∀ J ∈ (offDiag I).powerset,
      |P.insertion (r ⊔ links P.ends ξ ⊔ links (Prod.map x x) J) s A f| ≤ L) :
    |P.spinTotal r (A ∪ B) (fun c => pins x d c * f c) /
      P.spinTotal (r ⊔ s) (A ∪ B) (pins x d)| ≤
        (2 ^ (Fintype.card C * Fintype.card C) * P.q ^ Fintype.card C / ε) * L := by
  have hp := P.pins_positive (r ⊔ s) x (A ∪ B) hq hd hr
  have he := D.bound
  rw [← pins_partition _ _ _ hq x hd, ← hq] at he
  have hn := P.prescribed_sum r s hAB hq x hd hf hL hu
  have hu' := mul_le_mul (expansionCost_le hd)
    (pow_le_pow_right₀ P.one_le (Fintype.card_le_of_injective _ hd))
    (pow_nonneg P.q_pos.le _) (by positivity)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine hn.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hε]
  calc
    _ = expansionCost I * L * (ε * P.total (r ⊔ s) (A ∪ B)
          (fun ω => separated x (P.record r B ω))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he
      (mul_nonneg (expansionCost_nonneg I) hL)).trans (by
        rw [show expansionCost I * L * (P.q ^ Fintype.card I *
            P.spinTotal (r ⊔ s) (A ∪ B) (pins x d)) =
            expansionCost I * P.q ^ Fintype.card I * L *
              P.spinTotal (r ⊔ s) (A ∪ B) (pins x d) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hL) hp.le)

end Model

end Quench.FK
