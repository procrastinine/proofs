module

public import Quench.Kubo.SpinTable

/-!
# Exact polarization law for every number of colours

The response to two spin contrasts depends on them only through
their covariance under the uniform colour law. This is already true
on a finite ring, at every real time and temperature.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

/-- Inner product with respect to the uniform colour law. -/
def spinDot {C : Type*} [Fintype C] (f g : C → ℝ) : ℝ := (∑ a, f a * g a) / q C

omit [Nonempty C] [Fintype C] in
theorem two_colours {a b c d : C} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm C, σ a = c ∧ σ b = d := by
  let τ := Equiv.swap a c
  have h : τ a = c := Equiv.swap_apply_left a c
  have h' : c ≠ τ b := h ▸ τ.injective.ne hab
  refine ⟨τ.trans (Equiv.swap (τ b) d),?_,?_⟩
  · rw [Equiv.trans_apply,h,Equiv.swap_apply_of_ne_of_ne h' hcd]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

omit [Nonempty C] [Fintype C] in
theorem pair_invariant [Nontrivial C] {W : C → C → ℝ}
    (h : ∀ σ : Equiv.Perm C, ∀ a b, W (σ a) (σ b) = W a b) :
    ∃ d c : ℝ, ∀ a b, W a b = d * δ a b + c := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne C
  refine ⟨W x x - W x y,W x y,fun a b => ?_⟩
  by_cases hab : a = b
  · subst b
    have he := h (Equiv.swap x a) x x
    rw [Equiv.swap_apply_left] at he
    rw [δ_self,he,mul_one,sub_add_cancel]
  obtain ⟨σ,h₁,h₂⟩ := two_colours hxy hab
  have he := h σ x y
  rw [h₁,h₂] at he
  simp [he,δ,hab]

variable [NeZero n] [Nontrivial C]

theorem spin_scalar (β t : ℝ) (j : Fin n) :
    ∃ D : ℝ, ∀ f g : C → ℝ, ∑ a, f a = 0 →
      deriv (localized β t f g n j.val) 0 = D * spinDot f g := by
  obtain ⟨d,c,h⟩ := pair_invariant (W := spinTable (C := C) β t j) (fun σ => spin_invariant σ β t j)
  refine ⟨d*q C,fun f g hf => ?_⟩
  have he (a : C) : ∑ b, g b * spinTable β t j a b = d*g a + (∑ b, g b)*c := by
    simp only [h,mul_add,sum_add_distrib,← sum_mul,δ,mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,ite_true]
    ring
  rw [spin_table]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,hf,zero_mul,add_zero,
    mul_left_comm (f _) d,← mul_sum,spinDot]
  have hq : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

theorem polarization (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (β t : ℝ) (g : C → ℝ) (j : Fin n) :
    deriv (localized β t f g n j.val) 0 =
      spinDot f g * deriv (localized β t f f n j.val) 0 := by
  obtain ⟨D,h⟩ := spin_scalar (C := C) β t j
  have hv' : spinDot f f = 1 := hv
  rw [h _ _ hf,h _ _ hf,hv',mul_one,mul_comm]

end Quench.Potts.Kubo
end
