module

public import Quench.Kubo.Colour

/-!
# A table of response coefficients indexed by the two spin colours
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

omit [Nonempty C] in
theorem site_sum (j : Fin n) (f : C → ℝ) :
    Twist.site j f = ∑ a : C, f a • Twist.site j (δ a) := by
  ext x y
  by_cases e : x = y <;> simp [e,Twist.site,δ,Matrix.sum_apply]

omit [Nonempty C] in
theorem site_sum_complex (j : Fin n) (f : C → ℝ) :
    (Twist.site j f).map Complex.ofReal =
      ∑ a : C, (f a:ℂ) • (Twist.site j (δ a)).map Complex.ofReal := by
  ext x y
  by_cases e : x = y <;> simp [e,Twist.site,δ,Matrix.sum_apply,apply_ite Complex.ofReal]

variable [NeZero n]

theorem released_sum (β t : ℝ) (f : C → ℝ) (M : Matrix X X ℝ) :
    released β t f n M = ∑ a : C, f a * released β t (δ a) n M := by
  simp only [released_eq,observe_apply]
  rw [site_sum_complex]
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Finset.sum_div,mul_div_assoc]

theorem response_sum_detector (β t : ℝ) (f : C → ℝ) (B : Matrix X X ℝ) :
    responseForm β t f n B = ∑ a : C, f a * responseForm β t (δ a) n B := by
  have h := field_deriv β t f B
  simp only [released_sum β t f] at h
  exact h.unique (HasDerivAt.fun_sum fun a _ => (field_deriv β t (δ a) B).const_mul (f a))

def spinTable (β t : ℝ) {n : ℕ} (j : Fin n) (a b : C) :=
  deriv (localized β t (δ a) (δ b) n j.val) 0

theorem spin_table (β t : ℝ) (f g : C → ℝ) (j : Fin n) :
    deriv (localized β t f g n j.val) 0 = ∑ a, f a * ∑ b, g b * spinTable β t j a b := by
  rw [(localized_deriv β t f g j).deriv,response_sum_detector,site_sum]
  simp only [map_sum,map_smul,smul_eq_mul,spinTable,(localized_deriv _ _ _ _ j).deriv]

theorem spin_invariant (σ : Equiv.Perm C) (β t : ℝ) (j : Fin n) (a b : C) :
    spinTable β t j (σ a) (σ b) = spinTable β t j a b := by
  rw [spinTable,spinTable,colour_indicator]

end Quench.Potts.Kubo
end
