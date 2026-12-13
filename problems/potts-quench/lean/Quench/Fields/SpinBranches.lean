module

public import Quench.Fields.Crossing

/-!
# Coefficients of the four-spin function

The hypotheses after identifying the charged powers are the two chiral
null equations and the vacuum and mixed entries after the change of
basis. The two scalar normalizations are recovered, as is every
coefficient in both branches. The connection matrix entries are those
in Crossing.
-/

@[expose] public section
noncomputable section
namespace Quench.Virasoro.SpinEquation

def next (y u v : ℂ) : ℂ :=
  -((y-1)*(31/15-2*y)*u + (y-2)*(y-8/5)*v) / ((y+1/15)*(y-8/15))

/-- The unit-leading local solution. -/
def branch (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => next (x+1) 1 0
  | k+2 => next (x+↑(k+2)) (branch x (k+1)) (branch x k)

theorem normalized {x : ℂ} (hx : allowed x) : solves second x (branch x) := by
  have step {k : ℕ} (hk : 0 < k) (u v : ℂ) :
      (x+k+1/15)*(x+k-8/15)*next (x+k) u v +
      (x+k-1)*(31/15-2*(x+k))*u + (x+k-2)*(x+k-8/5)*v = 0 := by
    rw [next, mul_div_cancel₀ _ (leading_ne hx hk)]
    ring
  rintro (_ | _ | k)
  · rcases hx with rfl | rfl <;> norm_num [second, row, branch]
  · simpa [second, row, branch] using step (k := 1) (by decide) 1 0
  · simpa only [second, row, show k+2-1=k+1 by omega,
      show k+2-2=k by omega, ite_eq_left (show 0 ≤ k + 2 by omega),
      ite_eq_left (show 1 ≤ k + 2 by omega), ite_eq_left (show 2 ≤ k + 2 by omega),
      Nat.sub_zero, branch] using step (k := k+2) (by omega) (branch x (k+1)) (branch x k)

theorem scale {x : ℂ} {a : ℕ → ℂ} (ha : solves second x a) (t : ℂ) :
    solves second x (fun i => t * a i) := by
  intro k
  have he (j : ℕ) : row (fun i => t * a i) k j = t * row a k j := by
    unfold row
    split <;> simp
  have h := ha k
  unfold second at h ⊢
  simp only [he]
  linear_combination t * h

theorem determines {x : ℂ} (hx : allowed x)
    {a : ℕ → ℂ} (ha : solves second x a) (h0 : a 0 = 1)
    {C : ℕ → ℕ → ℂ} (hleft : ∀ n, solves sixth x (fun m => C m n))
    (hright : solves sixth x (C 0)) (m n : ℕ) :
    C m n = C 0 0 * a m * a n := by
  have hl := coefficient_uniqueness hx (hleft n) (scale ha (C 0 n)) (by simp [h0])
  have hr := coefficient_uniqueness hx hright (scale ha (C 0 0)) (by simp [h0])
  have hm := congrFun hl m
  change C m n = C 0 n * a m at hm
  rw [hm, congrFun hr n]
  ring

open Quench.Virasoro.Crossing

theorem four_spin_of_normalized {A B : ℕ → ℂ}
    (hA : solves second (-1/15) A) (hB : solves second (8/15) B)
    (A0 : A 0 = 1) (B0 : B 0 = 1)
    {F G : ℕ → ℕ → ℂ}
    (Fa : ∀ n, solves sixth (-1/15) (fun m => F m n))
    (Ga : ∀ n, solves sixth (8/15) (fun m => G m n))
    (Fb : solves sixth (-1/15) (F 0)) (Gb : solves sixth (8/15) (G 0))
    {u v : ℝ} (hu : F 0 0 = u) (hv : G 0 0 = v)
    (vac : u*a^2 + v*p^2 = 1) (off : u*a*b + v*p*q = 0) :
    (∀ m n, F m n = (spinSquare:ℂ) * A m * A n) ∧
    (∀ m n, G m n = 1/9 * B m * B n) ∧
    u*b^2 + v*q^2 = spinSquare/4 := by
  obtain ⟨eu, ev, ht⟩ := Crossing.unique vac off
  refine ⟨?_, ?_, ht⟩
  · intro m n
    rw [determines (Or.inl rfl) hA A0 Fa Fb, hu, eu]
  · intro m n
    rw [determines (Or.inr rfl) hB B0 Ga Gb, hv, ev]
    push_cast
    rfl

/-- The only free scalar data used here are the two connection
conditions on the neutral side. -/
theorem four_spin {F G : ℕ → ℕ → ℂ}
    (Fa : ∀ n, solves sixth (-1/15) (fun m => F m n))
    (Ga : ∀ n, solves sixth (8/15) (fun m => G m n))
    (Fb : solves sixth (-1/15) (F 0)) (Gb : solves sixth (8/15) (G 0))
    {u v : ℝ} (hu : F 0 0 = u) (hv : G 0 0 = v)
    (vac : u*a^2 + v*p^2 = 1) (off : u*a*b + v*p*q = 0) :
    (∀ m n, F m n = (spinSquare:ℂ) * branch (-1/15) m * branch (-1/15) n) ∧
    (∀ m n, G m n = 1/9 * branch (8/15) m * branch (8/15) n) ∧
    u*b^2 + v*q^2 = spinSquare/4 :=
  four_spin_of_normalized (normalized (Or.inl rfl)) (normalized (Or.inr rfl)) rfl rfl
    Fa Ga Fb Gb hu hv vac off

end Quench.Virasoro.SpinEquation
