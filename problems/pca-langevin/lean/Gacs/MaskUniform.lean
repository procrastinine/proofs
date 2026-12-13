import Gacs.CA

/-!
# Raising the order of independence by a common random shift

Each piece has an independent source, but the masks on different pieces
may use the same randomness. A query involving at most `2*k+1` colours
is too small to take more than `k` colours from two different pieces.
-/

noncomputable section
open Finset

namespace Gacs.Feedback.Mask

variable {I X A B G : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    [AddCommGroup G] [DecidableEq G] [Fintype G]

def ask (T : Finset X) (u v : X → G) : ℝ :=
  if ∀ x ∈ T, u x = v x then 1 else 0

def goal (G : Type*) [Fintype G] (T : Finset X) : ℝ :=
  ((Fintype.card G : ℝ)⁻¹) ^ T.card

def Uniform (k : ℕ) (p : A → ℝ) (x : A → X → G) : Prop :=
  ∀ (T : Finset X), T.card ≤ k → ∀ z : X → G,
    (∑ a, p a * ask T (x a) z) = goal G T

omit [Fintype G] in
theorem translate (T : Finset X) (x y z : X → G) :
    ask T (x+y) z = ask T x (z-y) := by
  unfold ask
  simp only [Pi.add_apply, Pi.sub_apply, eq_sub_iff_add_eq]

theorem shifted {k : ℕ} {p : A → ℝ} {x : A → X → G}
    (h : Uniform k p x) (T : Finset X) (ht : T.card ≤ k) (m z : X → G) :
    (∑ a, p a * ask T (x a + m) z) = goal G T := by
  simp only [translate]
  exact h T ht _

theorem average {k : ℕ} {q : B → ℝ} {y : B → X → G}
    (hy : Uniform k q y) (p : A → ℝ) (hp : (∑ a, p a) = 1)
    (x : A → X → G) (T : Finset X) (ht : T.card ≤ k) (z : X → G) :
    (∑ b, q b * ∑ a, p a * ask T (x a + y b) z) = goal G T := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a, p a * (∑ b, q b * ask T (y b + x a) z) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by rw [add_comm (y b)]; ring
    _ = _ := by simp only [shifted hy T ht, ← sum_mul, hp, one_mul]

omit [DecidableEq I] in
theorem sparse {k : ℕ} {t : I → ℕ} (h : ∑ i, t i ≤ 2*k + 1) {i j : I}
    (hi : k < t i) (hne : j ≠ i) : t j ≤ k := by
  classical
  have h₂ : t i + t j ≤ ∑ l, t l := by
    rw [← add_sum_erase univ t (mem_univ i)]
    exact Nat.add_le_add_left (single_le_sum (f := t) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hne, mem_univ _⟩)) _
  omega

theorem distribute {k : ℕ} {t : I → ℕ} (ht : ∑ i, t i ≤ 2*k+1)
    (q : B → ℝ) (hq : (∑ b, q b) = 1) (f : I → B → ℝ) (g : I → ℝ)
    (light : ∀ i, t i ≤ k → ∀ b, f i b = g i)
    (each : ∀ i, (∑ b, q b * f i b) = g i) :
    (∑ b, q b * ∏ i, f i b) = ∏ i, g i := by
  by_cases h : ∀ i, t i ≤ k
  · simp only [fun i => light i (h i), ← sum_mul, hq, one_mul]
  push Not at h
  obtain ⟨j, hj⟩ := h
  let v := ∏ i ∈ univ.erase j, g i
  have he (b : B) : (∏ i, f i b) = f j b * v := by
    rw [← mul_prod_erase univ (fun i => f i b) (mem_univ j)]
    congr 1
    exact prod_congr rfl fun i hi => light i (sparse ht hj (mem_erase.mp hi).1) b
  simp only [he, ← mul_assoc, ← sum_mul, each]
  exact mul_prod_erase univ g (mem_univ j)

theorem repeated {k : ℕ} (p : I → A → ℝ) (q : B → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (hq : ∑ b, q b = 1)
    (x : I → A → X → G) (y : I → B → X → G)
    (hx : ∀ i, Uniform k (p i) (x i)) (hy : ∀ i, Uniform (2*k+1) q (y i))
    (T : I → Finset X) (ht : (∑ i, (T i).card) ≤ 2*k+1) (z : I → X → G) :
    (∑ b, q b * ∑ a : I → A,
      (∏ i, p i (a i)) * ∏ i, ask (T i) (x i (a i) + y i b) (z i)) =
        ∏ i, goal G (T i) := by
  have he (b : B) :
      (∑ a : I → A, (∏ i, p i (a i)) * ∏ i, ask (T i) (x i (a i) + y i b) (z i)) =
      ∏ i, ∑ a, p i a * ask (T i) (x i a + y i b) (z i) := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro a _
    rw [prod_mul_distrib]
  simp only [he]
  apply distribute ht q hq
    (fun i b => ∑ a, p i a * ask (T i) (x i a + y i b) (z i)) (fun i => goal G (T i))
  · exact fun i hi b => shifted (hx i) (T i) hi (y i b) (z i)
  · intro i
    have hi : (T i).card ≤ 2*k+1 :=
      (single_le_sum (f := fun j => (T j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht
    exact average (hy i) (p i) (hp i) (x i) (T i) hi (z i)

end Gacs.Feedback.Mask
