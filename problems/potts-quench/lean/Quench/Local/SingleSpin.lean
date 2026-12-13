module

public import Quench.Local.ConditionalFlip

/-!
# Rigidity of a single outgoing Potts interaction

The common far-side end of the compressed Gibbs state cancels out.
Only two colour changes relative to the pin are needed. The proof compares
a commutator and a difference of squares, both of degree two.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix ComplexConjugate
namespace Flip

variable {C : Type*} [DecidableEq C] [Fintype C]

/-- A change of the phase is possible only at the self-dual coupling.
This uses faithful ordered moments through degree four in the two
environment states, which need not be equal. -/
theorem classify {x B D : ℂ} (hx : (1+x) * (1+conj x) = 1)
    (hB : conj B = B) (hD : conj D = D)
    {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c)
    {σ τ : Matrix C C ℂ →ₗ[ℂ] ℂ}
    (hs : ∀ T, σ (star T * T) = 0 → T = 0) (ht : ∀ T, τ (star T * T) = 0 → T = 0)
    (hm : ∀ l : List C, l.length ≤ 4 → σ (gap (Y 0 B b) l) = τ (gap (Y x D b) l)) :
    D = B ∧ (x = 0 ∨ B = Fintype.card C) := by
  have h := Matched.single (Y 0 B b) (Y x D b)
  have h₀ := Y_hermitian 0 B hB b
  have h₁ := Y_hermitian x D hD b
  have hcom := ((h a).mul (h c)).sub ((h c).mul (h a))
  have hid := hcom.identity h₀ h₁ ht hm (ordinary_commute B ha hc hac)
  have hk : skew C x D = 0 := by
    rw [← commutator x D ha hc hac, hid, Matrix.zero_apply]
  have hsk : skew C 0 B = 0 := by simp [skew]
  have hd := ((h a).mul (h a)).sub ((h c).mul (h c))
  have hpair := (h a).sub (h c)
  have he := (hd.sub ((hpair.smul B).mono (by decide))).identity h₀ h₁ ht hm
    (sub_eq_zero.mpr (square_sub 0 B ha hc hsk))
  rw [square_sub x D ha hc hk, ← sub_smul] at he
  have heq : D = B := by
    rcases smul_eq_zero.mp he with hb | hy
    · exact sub_eq_zero.mp hb
    have hf := of_flat x D ha hc hac hy
    have h' := Matched.single (Y x D b) (Y 0 B b)
    have hz := (((h' a).sub (h' c)).mono (n := 2) (by decide)).identity h₁ h₀ hs
      (fun l hl => (hm l hl).symm) hy
    exact hf.2.trans (of_flat 0 B ha hc hac hz).2.symm
  refine ⟨heq, ?_⟩
  rw [skew_phase hx, heq] at hk
  rcases mul_eq_zero.mp hk with hn | hn
  · exact Or.inr (sub_eq_zero.mp hn).symm
  · rw [Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hn
    exact Or.inl hn

/-- The result for a unit complex phase z and real bond energies. -/
theorem single_spin {z : ℂ} (hz : z * conj z = 1) (B d : ℝ)
    {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c)
    {σ τ : Matrix C C ℂ →ₗ[ℂ] ℂ}
    (hs : ∀ T, σ (star T * T) = 0 → T = 0) (ht : ∀ T, τ (star T * T) = 0 → T = 0)
    (hm : ∀ l : List C, l.length ≤ 4 → σ (gap (Y 0 B b) l) =
      τ (gap (Y (z-1) ((d:ℂ) + (z-1) * conj (z-1)) b) l)) :
    (z = 1 ∧ d = B) ∨
      (B = Fintype.card C ∧ d = Fintype.card C - ‖z-1‖ ^ 2) := by
  have hx : (1 + (z-1)) * (1 + conj (z-1)) = 1 := by
    simp [add_sub_cancel, hz]
  rw [Complex.mul_conj] at hm
  obtain ⟨h₁, h₂⟩ := classify hx (Complex.conj_ofReal B)
    (D := (d : ℂ) + Complex.normSq (z-1)) (by simp) ha hc hac hs ht hm
  have hd : d + ‖z-1‖ ^ 2 = B := by
    apply Complex.ofReal_injective
    rw [Complex.sq_norm, Complex.ofReal_add, h₁]
  cases h₂ with
  | inl h =>
    have he := sub_eq_zero.mp h
    exact Or.inl ⟨he, by simpa [he] using hd⟩
  | inr h =>
    have hb : B = Fintype.card C := Complex.ofReal_injective (by simpa using h)
    exact Or.inr ⟨hb, eq_sub_of_add_eq (hd.trans hb)⟩

end Flip

end Quench.LocalQuench
end
