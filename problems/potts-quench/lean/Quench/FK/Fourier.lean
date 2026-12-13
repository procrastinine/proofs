module

public import Quench.FK.Bond
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Real observables with nonnegative character coefficients

On a finite abelian colour group the normalized equality of two
spins is an average over all nonconstant characters of the difference.
Products, positive averages and additive substitutions hence preserve
the class of observables considered here.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def quadrature (χ : AddChar A ℂ) (x : A) := (χ x).re

inductive PositiveFourier : (A → ℝ) → Prop where
  | basic (χ : AddChar A ℂ) : PositiveFourier (quadrature χ)
  | scale (c : ℝ) {f : A → ℝ} (hc : 0 ≤ c) (hf : PositiveFourier f) :
      PositiveFourier (fun x => c * f x)
  | add {f g : A → ℝ} (hf : PositiveFourier f) (hg : PositiveFourier g) :
      PositiveFourier (fun x => f x + g x)

theorem quadrature_mul [Finite A] (χ ψ : AddChar A ℂ) (x : A) :
    quadrature χ x * quadrature ψ x =
      (1/2:ℝ) * (quadrature (χ+ψ) x + quadrature (χ+ -ψ) x) := by
  simp only [quadrature,AddChar.add_apply,AddChar.neg_apply',AddChar.inv_apply_eq_conj,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

namespace PositiveFourier

variable {f g : A → ℝ}

theorem pull (hf : PositiveFourier f) (φ : B →+ A) :
    PositiveFourier (fun y => f (φ y)) := by
  induction hf with
  | basic χ => exact basic (χ.compAddMonoidHom φ)
  | scale c hc _ ih => exact ih.scale c hc
  | add _ _ ih jk => exact ih.add jk

theorem mul [Finite A] (hf : PositiveFourier f) (hg : PositiveFourier g) :
    PositiveFourier (fun x => f x * g x) := by
  induction hf with
  | scale c hc _ ih =>
    simp only [mul_assoc]
    exact ih.scale c hc
  | add _ _ ih jk =>
    simp only [add_mul]
    exact ih.add jk
  | basic χ =>
    induction hg with
    | basic ψ =>
      simp_rw [quadrature_mul]
      exact ((basic _).add (basic _)).scale _ (by norm_num)
    | scale c hc _ ih =>
      simp only [mul_left_comm (quadrature χ _)]
      exact ih.scale c hc
    | add _ _ ih jk =>
      simp only [mul_add]
      exact ih.add jk

theorem one : PositiveFourier (fun _ : A => (1:ℝ)) := by
  have he : quadrature (0 : AddChar A ℂ) = fun _ => 1 := by funext; simp [quadrature]
  exact he ▸ basic (0 : AddChar A ℂ)

theorem zero : PositiveFourier (fun _ : A => (0:ℝ)) := by
  simpa only [zero_mul] using (one (A := A)).scale 0 le_rfl

theorem pow [Finite A] (hf : PositiveFourier f) (n : ℕ) :
    PositiveFourier (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (A := A))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {I : Type*} (s : Finset I) {F : I → A → ℝ}
    (h : ∀ i ∈ s, PositiveFourier (F i)) :
    PositiveFourier (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (A := A))
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert hi]
    exact h.1.add (ih h.2)

theorem average {I : Type*} [Fintype I] {F : I → A → ℝ}
    (h : ∀ i, PositiveFourier (F i)) :
    PositiveFourier (fun x => (∑ i, F i x) / Fintype.card I) := by
  simp only [div_eq_inv_mul]
  exact (sum univ fun i _ => h i).scale _ (by positivity)

variable {C : Type*} [Fintype C] [DecidableEq C] [AddCommGroup C]

theorem difference {V : Type*} (a : V × V) (h : 1 < q C) :
    PositiveFourier (bond (C := C) a) := by
  let φ : (V → C) →+ C := {
    toFun c := c a.1 - c a.2
    map_zero' := by simp
    map_add' := by intro x y; simp; abel }
  let D := (univ : Finset (AddChar C ℂ)).erase 0
  have hc (c : V → C) :
      (∑ χ ∈ D, quadrature χ (φ c)) = q C * δ (c a.1) (c a.2) - 1 := by
    apply eq_sub_of_add_eq
    rw [show (1:ℝ) = quadrature (0 : AddChar C ℂ) (φ c) by simp [quadrature],
      sum_erase_add univ (fun χ => quadrature χ (φ c)) (mem_univ _)]
    simp only [quadrature,← Complex.re_sum,AddChar.sum_apply_eq_ite]
    simp [φ,δ,q,sub_eq_zero,mul_ite]
    split <;> simp
  have hp : PositiveFourier (fun c : C => ∑ χ ∈ D, quadrature χ c) :=
    sum D (fun χ _ => basic χ)
  have he : bond (C := C) a =
      fun c => (q C-1)⁻¹ * ∑ χ ∈ D, quadrature χ (φ c) := by
    funext c
    rw [bond,div_eq_inv_mul,hc]
  rw [he]
  exact (hp.pull φ).scale _ (inv_nonneg.mpr (sub_nonneg.mpr h.le))

end PositiveFourier

end Quench.FK
