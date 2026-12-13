module

public import Squeezing.HomogeneousPencil
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

@[expose] public section

/-!
# Polynomial determinants with algebraic coefficients
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open Polynomial

abbrev numbers := algebraicClosure ℚ ℂ

def Poly (f : ℝ → ℂ) : Prop :=
  ∃ p : Polynomial numbers, ∀ x : ℝ, aeval (x:ℂ) p = f x

namespace Poly

variable {f g : ℝ → ℂ}

theorem constant {a : ℂ} (h : a ∈ numbers) : Poly (fun _ => a) :=
  ⟨C (⟨a,h⟩ : numbers),fun x => by rw [aeval_C]; rfl⟩

theorem parameter : Poly (fun x => (x:ℂ)) := ⟨X,fun _ => aeval_X _⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x-g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

theorem neg (hf : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

theorem pow (hf : Poly f) (n : ℕ) : Poly (fun x => f x^n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun x => by rw [map_pow,hp]⟩

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

omit [DecidableEq ι] in
theorem sum {f : ι → ℝ → ℂ} (h : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i, f i x) := by
  choose p hp using h
  exact ⟨∑ i, p i,fun x => by rw [map_sum];simp only [hp]⟩

omit [DecidableEq ι] in
theorem prod {f : ι → ℝ → ℂ} (h : ∀ i, Poly (f i)) :
    Poly (fun x => ∏ i, f i x) := by
  choose p hp using h
  exact ⟨∏ i, p i,fun x => by rw [map_prod];simp only [hp]⟩

theorem det {A : ℝ → Matrix σ σ ℂ} (h : ∀ i j, Poly (fun u => A u i j)) :
    Poly (fun t => (A t).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro p
  exact (constant (numbers.intCast_mem _)).mul (prod fun i => h (p i) i)

theorem test (n : ι → ℤ) {z : ℂ} (hz : z ∈ numbers) {A : ℝ → Matrix σ σ ℂ}
    (h : ∀ i j, Poly (fun u => A u i j)) :
    Poly (fun t => (Relations.test n z (A t)).det) := by
  apply det
  intro x y
  simp only [Relations.test,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sub
  · apply sum
    intro i
    refine (constant (numbers.intCast_mem (n i))).mul ?_
    simp only [Relations.single,Relations.tensor,Matrix.of_apply]
    apply prod
    intro j
    by_cases e : i = j
    · simp only [ite_eq_left e]
      exact h _ _
    simp only [ite_eq_right e]
    exact constant (by rw [Matrix.one_apply];split <;> simp)
  exact constant (numbers.mul_mem hz (by rw [Matrix.one_apply];split <;> simp))

theorem transport (hf : Poly f) {x : ℝ} (hx : Transcendental ℚ (x:ℂ))
    (h0 : f x = 0) (y : ℝ) : f y = 0 := by
  obtain ⟨p,hp⟩ := hf
  have he : p = 0 := (transcendental_iff.mp hx.algebraicClosure) p ((hp x).trans h0)
  rw [← hp,he,map_zero]

end Poly

end Squeezing.Homogeneous
